module

public import ONModel3D.StatisticalMechanics.Cylinder.Casimir.Action

/-! The scalar does not depend on the chosen realization of the
coordinate paths or their derivatives. For an internal type it can
be read directly from the canonical generators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Casimir

open Finset
open scoped InnerProductSpace Matrix

variable {N d : ℕ+} {i j : Fin N} {R : Action N d} {c c' : ℝ}

theorem canonical {r : ℝ → GroupO N} (h : i ≠ j) (hr : ∀ t, (r t).val = plane i j t) :
    r = rot h := funext fun t => Subtype.ext (hr t)

theorem unique (hc : HasCasimir R c) (hc' : HasCasimir R c') : c = c' := by
  obtain ⟨A, ha, h⟩ := hc
  obtain ⟨B, hb, h'⟩ := hc'
  have he (i j : Fin N) (hij : i < j) : A i j = B i j := by
    obtain ⟨r, hr, h₁⟩ := ha i j hij
    obtain ⟨s, hs, h₂⟩ := hb i j hij
    rw [canonical hij.ne hr] at h₁
    rw [canonical hij.ne hs] at h₂
    exact LinearMap.ext fun v => (h₁ v).unique (h₂ v)
  obtain ⟨v, hv⟩ := exists_ne (0 : Carrier d)
  apply Complex.ofReal_injective
  apply smul_left_injective ℂ hv
  change (c:ℂ) • v = (c':ℂ) • v
  rw [← h, ← h']
  refine congrArg Neg.neg (sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_)
  rw [he i j (mem_Ioi.mp hj)]

theorem equation (hR : IsType R) (hc : HasCasimir R c) (v : Carrier d) :
    -(∑ i, ∑ j ∈ Ioi i, D hR i j (D hR i j v)) = (c:ℂ) • v := by
  obtain ⟨A, ha, h⟩ := hc
  rw [← h]
  refine congrArg Neg.neg (sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_)
  have hij := mem_Ioi.mp hj
  obtain ⟨r, hr, h₁⟩ := ha i j hij
  rw [canonical hij.ne hr] at h₁
  have he : D hR i j = A i j :=
    LinearMap.ext fun x => (hasDerivAt_rot hR hij.ne x).unique (h₁ x)
  rw [he]

theorem of_equation (hR : IsType R)
    (h : ∀ v, -(∑ i, ∑ j ∈ Ioi i, D hR i j (D hR i j v)) = (c:ℂ) • v) :
    HasCasimir R c :=
  ⟨D hR, fun _ _ hij => ⟨rot hij.ne, rot_val hij.ne, hasDerivAt_rot hR hij.ne⟩, h⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Casimir
end
