/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described at the end of this file.
Authors: Per Alexandersson

Source: https://github.com/PerAlexandersson/RealRooted/blob/8b6dd48b611bd21c765211f96fcd5d1001c896ed/RealRooted/Mathlib/RingTheory/MvPolynomial/Hyperbolic.lean
Imported from Lean v4.36.0 for the line restrictions of continuity/cone-heat.md.
The license text is reproduced below.
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Hyperbolic multivariate polynomials

This file contains definitions intended for upstreaming to
`Mathlib.RingTheory.MvPolynomial.Hyperbolic`.
-/

@[expose] public section

open Polynomial

namespace MvPolynomial

noncomputable section

/-- Restrict a multivariate polynomial to the affine line `x + t e`. -/
def affineLineRestriction {σ R : Type*} [CommSemiring R]
    (x e : σ → R) (P : MvPolynomial σ R) : R[X] :=
  eval₂Hom Polynomial.C
    (fun i => Polynomial.C (x i) + Polynomial.C (e i) * Polynomial.X) P

@[simp] theorem eval_affineLineRestriction
    {σ R : Type*} [CommSemiring R] (x e : σ → R)
    (P : MvPolynomial σ R) (t : R) :
    (affineLineRestriction x e P).eval t =
      MvPolynomial.eval (fun i => x i + e i * t) P := by
  unfold affineLineRestriction
  change Polynomial.evalRingHom t
      (eval₂Hom Polynomial.C
        (fun i => Polynomial.C (x i) + Polynomial.C (e i) * Polynomial.X) P) = _
  rw [MvPolynomial.map_eval₂Hom]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
  have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id R := by
    ext c
    simp
  rw [hC]
  rfl

private theorem coeff_prod_affine_pow_total
    {σ R : Type*} [CommSemiring R] (s : Finset σ)
    (a b : σ → R) (e : σ → ℕ) :
    (∏ i ∈ s,
      (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) ^ e i).coeff
        (∑ i ∈ s, e i) =
      ∏ i ∈ s, b i ^ e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      let g : σ → R[X] := fun j =>
        Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X
      have hlin (j : σ) : (g j).natDegree ≤ 1 := by
        apply (Polynomial.natDegree_add_le _ _).trans
        exact max_le (by simp)
          ((Polynomial.natDegree_C_mul_le (b j) Polynomial.X).trans
            Polynomial.natDegree_X_le)
      have hpow (j : σ) : ((g j) ^ e j).natDegree ≤ e j := by
        simpa using Polynomial.natDegree_pow_le_of_le (e j) (hlin j)
      have hrest :
          (∏ j ∈ s, (g j) ^ e j).natDegree ≤ ∑ j ∈ s, e j :=
        (Polynomial.natDegree_prod_le s fun j => (g j) ^ e j).trans
          (Finset.sum_le_sum fun j hj => hpow j)
      have hcoeff : ((g i) ^ e i).coeff (e i) = b i ^ e i := by
        simpa [g] using
          Polynomial.coeff_pow_of_natDegree_le (m := e i) (hlin i)
      simp only [Finset.prod_insert hi, Finset.sum_insert hi]
      rw [Polynomial.coeff_mul_add_eq_of_natDegree_le (hpow i) hrest,
        hcoeff, ih]

private theorem natDegree_prod_affine_pow_le_total
    {σ R : Type*} [CommSemiring R] (s : Finset σ)
    (a b : σ → R) (e : σ → ℕ) :
    (∏ i ∈ s,
      (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) ^ e i).natDegree ≤
      ∑ i ∈ s, e i := by
  classical
  apply (Polynomial.natDegree_prod_le s fun i =>
    (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) ^ e i).trans
  apply Finset.sum_le_sum
  intro i hi
  have hlin :
      (Polynomial.C (a i) +
        Polynomial.C (b i) * Polynomial.X).natDegree ≤ 1 := by
    apply (Polynomial.natDegree_add_le _ _).trans
    exact max_le (by simp)
      ((Polynomial.natDegree_C_mul_le (b i) Polynomial.X).trans
        Polynomial.natDegree_X_le)
  simpa using Polynomial.natDegree_pow_le_of_le (e i) hlin

/-- An affine-line restriction has univariate degree at most the total degree
of the multivariate polynomial. -/
theorem natDegree_affineLineRestriction_le
    {σ R : Type*} [CommSemiring R] (a b : σ → R)
    (P : MvPolynomial σ R) :
    (affineLineRestriction a b P).natDegree ≤ P.totalDegree := by
  classical
  unfold affineLineRestriction
  change (MvPolynomial.eval₂ Polynomial.C
    (fun i => Polynomial.C (a i) +
      Polynomial.C (b i) * Polynomial.X) P).natDegree ≤ P.totalDegree
  rw [MvPolynomial.eval₂_eq]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  exact (natDegree_prod_affine_pow_le_total m.support a b m).trans
    (MvPolynomial.le_totalDegree hm)

/-- The top coefficient of an affine-line restriction of a homogeneous
polynomial is its evaluation on the direction vector. -/
theorem IsHomogeneous.coeff_affineLineRestriction
    {σ R : Type*} [CommSemiring R] {P : MvPolynomial σ R} {d : ℕ}
    (hP : P.IsHomogeneous d) (a b : σ → R) :
    (affineLineRestriction a b P).coeff d = MvPolynomial.eval b P := by
  classical
  unfold affineLineRestriction
  change (MvPolynomial.eval₂ Polynomial.C
    (fun i => Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) P).coeff d = _
  rw [MvPolynomial.eval₂_eq, Polynomial.finsetSum_coeff,
    MvPolynomial.eval_eq]
  apply Finset.sum_congr rfl
  intro m hm
  rw [hP.degree_eq_sum_deg_support hm, Polynomial.coeff_C_mul,
    coeff_prod_affine_pow_total]

/-- An affine-line restriction of a degree-`d` homogeneous polynomial has
univariate degree at most `d`. -/
theorem IsHomogeneous.natDegree_affineLineRestriction_le
    {σ R : Type*} [CommSemiring R] {P : MvPolynomial σ R} {d : ℕ}
    (hP : P.IsHomogeneous d) (a b : σ → R) :
    (affineLineRestriction a b P).natDegree ≤ d := by
  classical
  unfold affineLineRestriction
  change (MvPolynomial.eval₂ Polynomial.C
    (fun i => Polynomial.C (a i) +
      Polynomial.C (b i) * Polynomial.X) P).natDegree ≤ d
  rw [MvPolynomial.eval₂_eq]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  rw [hP.degree_eq_sum_deg_support hm]
  exact natDegree_prod_affine_pow_le_total m.support a b m

/-- If the value at the direction vector is nonzero, a homogeneous
affine-line restriction has exactly the homogeneous degree. -/
theorem IsHomogeneous.natDegree_affineLineRestriction_eq
    {σ R : Type*} [CommSemiring R]
    {P : MvPolynomial σ R} {d : ℕ}
    (hP : P.IsHomogeneous d) (a b : σ → R)
    (hb : MvPolynomial.eval b P ≠ 0) :
    (affineLineRestriction a b P).natDegree = d :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (hP.natDegree_affineLineRestriction_le a b)
    ((hP.coeff_affineLineRestriction a b).trans_ne hb)

/-- Restrict a multivariate polynomial to the linear plane spanned by `e` and
`u`, with plane coordinates indexed by `Fin 2`. -/
def linearPlaneRestriction {σ R : Type*} [CommSemiring R]
    (e u : σ → R) (P : MvPolynomial σ R) : MvPolynomial (Fin 2) R :=
  MvPolynomial.aeval
    (fun i => MvPolynomial.C (e i) * MvPolynomial.X 0 +
      MvPolynomial.C (u i) * MvPolynomial.X 1) P

@[simp] theorem eval_linearPlaneRestriction
    {σ R : Type*} [CommSemiring R] (e u : σ → R)
    (P : MvPolynomial σ R) (z : Fin 2 → R) :
    MvPolynomial.eval z (linearPlaneRestriction e u P) =
      MvPolynomial.eval (fun i => e i * z 0 + u i * z 1) P := by
  unfold linearPlaneRestriction
  change MvPolynomial.eval₂Hom (RingHom.id R) z
      (eval₂Hom MvPolynomial.C
        (fun i => MvPolynomial.C (e i) * MvPolynomial.X 0 +
          MvPolynomial.C (u i) * MvPolynomial.X 1) P) = _
  rw [MvPolynomial.map_eval₂Hom]
  have hC : (MvPolynomial.eval₂Hom (RingHom.id R) z).comp
      MvPolynomial.C = RingHom.id R := by
    ext c
    simp
  rw [hC]
  apply MvPolynomial.eval₂_congr _ _
  intro i _ _ _
  simp

/-- A polynomial is hyperbolic at `e` when it does not vanish there and every
affine-line restriction in direction `e` splits over the coefficient semiring.
For the standard notion, use this predicate with a homogeneity hypothesis. -/
def HyperbolicAt {σ R : Type*} [CommSemiring R]
    (P : MvPolynomial σ R) (e : σ → R) : Prop :=
  MvPolynomial.eval e P ≠ 0 ∧
    ∀ x : σ → R, (affineLineRestriction x e P).Splits

end

end MvPolynomial

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!) The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
