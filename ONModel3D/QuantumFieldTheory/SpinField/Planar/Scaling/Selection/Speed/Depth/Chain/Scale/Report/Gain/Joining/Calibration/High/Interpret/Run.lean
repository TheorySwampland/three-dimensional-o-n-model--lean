module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Interpret.Match

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Interpret

open Network Network.Flow Finset
open Network.Flow.Slot (Local Mass Room armLabel)

variable {κ : Type} [Fintype κ] {F : Frame κ} {a γ u : ℝ} {η : Wide}
    {H : Type} [AddCommGroup H] [Module ℝ H]
    {f : Local F u → H} {x : Mass F u} {y : H}
variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

local notation "E" => Mass F u
local notation "V" => (κ → ℝ)

structure Realizes (h : Room F u η γ) (p : Slot.Placement F u) (a : ℝ) (f : Local F u → H)
    (B : Mark.Chain κ ℝ H) (D : V →L[ℝ] V) (r : E →L[ℝ] V) : Prop where
  positive : 0 < a
  arms : ∀ n w, f (armLabel h.fit h.upper h.lower n w) = B.marked n (f w)
  emit : ∀ v, Match a η f (p.column η v) (B.F v)
  gather : ∀ w, r (High.atom a η w) = B.G (f w)
  dual : ∀ v, D v = B.D v

namespace Realizes

variable {h : Room F u η γ} {p : Slot.Placement F u} {B : Mark.Chain κ ℝ H}
    {D : (κ → ℝ) →L[ℝ] (κ → ℝ)} {r : Mass F u →L[ℝ] (κ → ℝ)}
    (t : Realizes h p a f B D r) (hx : Match a η f x y)
local notation "C" => B.weighted (a*γ)
local notation "R" => renewal (fun j => a • h.advance j) (p.column η) D r

include t hx

omit [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem run (n : ℕ) : Match a η f (R n x) (((C).T^n) y) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [renewal,pow_zero]; exact hx
    | succ n =>
      rw [renewal,_root_.add_apply,_root_.sum_apply,(C).unfold_step]
      refine (hx.advance h t.positive B t.arms n).add (Match.sum _ fun j hj => ?_)
      have hs : D (r (R (n-j) x)) = (C).signal y (n-j) := by
        rw [(ih (n-j) (by omega)).read r B.G t.gather,t.dual]
        obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero
          (Nat.sub_pos_of_lt (mem_range.mp hj)).ne'
        rw [hm,Mark.Chain.signal]
        rfl
      simp only [ContinuousLinearMap.comp_apply,hs]
      exact (t.emit _).advance h t.positive B t.arms j

omit [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem lift (n : ℕ) : Match a η f (raw h p a D r n x) ((B.T^n) y) := by
  have hi := Match.smul (((a*γ)⁻¹)^n) (t.run hx n)
  rw [B.weighted_power,smul_smul,← mul_pow,inv_mul_cancel₀ (mul_pos t.positive h.radius).ne',
    one_pow,one_smul] at hi
  exact hi

end Realizes
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Interpret
end
