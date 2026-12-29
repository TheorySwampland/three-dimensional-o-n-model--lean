module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Turn.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Stereographic reflection of compact magnetic tests. Its pole is
removed before acting on the original field law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere

open Critical Filter MeasureTheory Set Real
open QFTInfra.Foundation (Point radius)
open Stress.Multiple.Expansion.Window (Block placeTest placeTest_support placeTest_image
  placeTest_compact kelvin kelvin_acts)
open UniqueCFT.Kelvin (Good)
open scoped Topology

def ratio (a : Point 2) : Spacing := ⟨4 + radius a ^ 2, add_pos_of_pos_of_nonneg (by norm_num) (sq_nonneg _)⟩

def recenter (Δ : ℝ) (a : Point 2) (f : RealTest) :=
  placeTest Δ ⟨1,one_pos⟩ (-a) f

def turned (Δ : ℝ) (a : Point 2) (f : RealTest) :=
  placeTest Δ (ratio a) a (kelvin Δ (recenter Δ a f))

variable {μ : FieldLaw 2} {a x : Point 2} {Δ : ℝ} {f : RealTest}

theorem recenter_good (Δ : ℝ) (hf : HasCompactSupport ⇑f) (ha : a ∉ tsupport ⇑f) :
    Good (recenter Δ a f) := by
  refine ⟨placeTest_compact _ _ _ hf, fun h => ?_⟩
  obtain ⟨y,hy,he⟩ := placeTest_support Δ ⟨1,one_pos⟩ (-a) hf h
  change (1:ℝ) • y + -a = 0 at he
  rw [one_smul,← sub_eq_add_neg,sub_eq_zero] at he
  exact ha (he ▸ hy)

theorem turned_compact (Δ : ℝ) (hf : HasCompactSupport ⇑f) (ha : a ∉ tsupport ⇑f) :
    HasCompactSupport ⇑(turned Δ a f) :=
  placeTest_compact _ _ _ ((kelvin_acts Δ).good (recenter_good Δ hf ha)).1

theorem turned_at (Δ : ℝ) (hf : HasCompactSupport ⇑f) (ha : a ∉ tsupport ⇑f) :
    turned Δ a f a = 0 := by
  have h := placeTest_image Δ (ratio a) a (kelvin Δ (recenter Δ a f)) 0
  rw [smul_zero,zero_add,image_eq_zero_of_notMem_tsupport
    ((kelvin_acts Δ).good (recenter_good Δ hf ha)).2,mul_zero] at h
  exact h

theorem turned_apply (Δ : ℝ) (hf : HasCompactSupport ⇑f) (ha : a ∉ tsupport ⇑f)
    (hx : x ≠ a) :
    turned Δ a f (turn a x) = factor a x ^ (Δ-3) * f x := by
  have h := placeTest_image Δ ⟨1,one_pos⟩ (-a) f x
  change recenter Δ a f ((1:ℝ) • x + -a) = (1:ℝ) ^ (Δ-3) * f x at h
  rw [one_smul,← sub_eq_add_neg,Real.one_rpow,one_mul] at h
  let y := UniqueCFT.Kelvin.inv (x-a)
  change placeTest Δ (ratio a) a (kelvin Δ (recenter Δ a f))
    ((ratio a).val • y + a) = _
  rw [placeTest_image,kelvin_acts Δ _ (recenter_good Δ hf ha)]
  change (4 + radius a ^ 2) ^ (Δ-3) * (radius y ^ (2*Δ-6) *
    recenter Δ a f (UniqueCFT.Kelvin.inv y)) = _
  have hn : 0 ≤ radius (x-a) := Real.sqrt_nonneg _
  rw [show y = UniqueCFT.Kelvin.inv (x-a) from rfl,UniqueCFT.Kelvin.inv_inv,h,
    show radius (UniqueCFT.Kelvin.inv (x-a)) = (radius (x-a))⁻¹ from
      UniqueCFT.Kelvin.radius_inv (sub_ne_zero.mpr hx),factor,
    Real.div_rpow (by positivity) (sq_nonneg _),Real.inv_rpow hn,
    show 2*Δ-6 = (↑(2:ℕ) : ℝ)*(Δ-3) by push_cast; ring,
    Real.rpow_natCast_mul hn,div_eq_mul_inv,mul_assoc]

theorem turned_law (hc : Stress.ConformalLaw μ Δ) {n : ℕ} (f : Fin n → RealTest)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (ha : ∀ i, a ∉ tsupport ⇑(f i)) :
    Stress.SameLaw μ (fun i => componentTest 0 (f i))
      (fun i => componentTest 0 (turned Δ a (f i))) := by
  let B : Block := ⟨n,fun _ => 0,f⟩
  have hb : B.compact := hf
  have hg : (B.place Δ ⟨1,one_pos⟩ (-a)).good := fun i => recenter_good Δ (hf i) (ha i)
  exact Eq.trans (Block.place_law hc hb ⟨1,one_pos⟩ (-a))
    (Eq.trans (Block.invert_law hc hg) (Block.place_law hc (hg.invert Δ).compact (ratio a) a))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere
end
