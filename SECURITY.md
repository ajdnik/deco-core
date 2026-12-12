# Security Policy

## Supported versions

Only the latest released version of `deco-core` receives fixes.

## Reporting a vulnerability

Report privately through GitHub:
[Report a vulnerability](https://github.com/ajdnik/deco-core/security/advisories/new).

Do not open a public issue or pull request for a suspected vulnerability.

Include the affected version, a minimal reproduction, and the impact you see.
Expect an acknowledgement within a week and a status update within two weeks.
Fixes are released as patch versions and credited in the advisory unless you ask
otherwise.

## Scope

In scope: panics, arithmetic overflow, undefined or non-terminating behavior on
any input the public API accepts, and unsound or malicious-input handling in
the `serde` persistence types.

Also in scope: results that disagree with the published Bühlmann ZH-L16 model
or its Gradient Factor formulation. These are correctness bugs, so report them
as normal issues unless they can be triggered by untrusted input.

Out of scope: use of this crate for real dive planning. It is
**not certified for use as life support**. See the README.
