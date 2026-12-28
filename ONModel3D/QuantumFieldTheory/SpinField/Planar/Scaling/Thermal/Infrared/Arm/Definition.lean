module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Path.Legal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sign.Weakening

/-! The bound on a radial variable records the actual temperature.
Shrinking either coordinate preserves this bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm

open StatisticalMechanics NonGaussian
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap.Arm.Band.Path

/-- Uniform transverse response at the indicated coupling. -/
def Response (β : ℝ) (Ω S T : Finset Site) (δ : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → Angle.cross (Angle.start Ω) (Angle.stop Ω) (fun _ => β)
    (Angle.supported Ω S t) (Angle.supported Ω T t) ≤ δ

variable {Ω S T : Finset Site} {d β δ : ℝ} {p : Node Ω → ℝ}

theorem Response.mono {γ : ℝ} (h : Response β Ω S T δ) (hd : Disjoint S T)
    (hg : 0 ≤ γ) (hle : γ ≤ β) : Response γ Ω S T δ := by
  intro t ht
  have hn (D : Finset Site) : 0 ≤ Angle.supported Ω D t := fun _ => ite_nonneg ht.le le_rfl
  refine (Angle.cross_mono _ _ (fun _ => hg) (fun _ => hle) (hn S) (hn T)
    le_rfl le_rfl ?_).trans (h t ht)
  intro x
  by_cases hs : x.val ∈ S
  · simp [Angle.supported, Finset.disjoint_left.mp hd hs]
  · simp [Angle.supported, hs]

theorem response_of_critical (h : Angle.UniformCross Ω S T δ) (hd : Disjoint S T)
    (hb : 0 ≤ β) (hle : β ≤ betaChi) : Response β Ω S T δ :=
  Response.mono (β := betaChi) h hd hb hle

/-- The network uses the critical coupling, with the radial variables
bounded above by the square root of the temperature ratio. -/
structure Capped (d : ℝ) (S T : Finset Site) (p : Node Ω → ℝ) : Prop where
  legal : Legal S T p
  cap : ∀ x, p x ≤ d

theorem constant (hd : d ∈ Set.Icc (0 : ℝ) 1) (Ω S T : Finset Site) :
    Capped d (Ω := Ω) S T (fun _ => d) :=
  ⟨⟨fun _ => hd, fun _ _ _ _ => rfl⟩, fun _ => le_rfl⟩

theorem Capped.reduce (hp : Capped d S T p) (x : Node Ω) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : Capped d S T (shrink S T x t p) := by
  refine ⟨hp.legal.reduce x ht, fun y => ?_⟩
  unfold shrink
  split
  · exact (mul_le_of_le_one_left (hp.legal.bound y).1 ht.2).trans (hp.cap y)
  · exact hp.cap y

theorem exists_cap (hb : 0 ≤ β) (hle : β ≤ betaChi) :
    ∃ d ∈ Set.Icc (0 : ℝ) 1, betaChi * d * d = β := by
  have hc := NonGaussian.Threshold.betaChi_pos
  refine ⟨Real.sqrt (β / betaChi), ⟨Real.sqrt_nonneg _, ?_⟩, ?_⟩
  · exact Real.sqrt_le_one.mpr ((div_le_one hc).mpr hle)
  rw [mul_assoc, ← sq, Real.sq_sqrt (div_nonneg hb hc.le), mul_div_cancel₀ _ hc.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm
end
