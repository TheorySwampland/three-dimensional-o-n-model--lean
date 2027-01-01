module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Regroup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Budget.Direct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Pad

/-! An exterior can be a mixture of spherical and cubic probes.
The tests change only at phase zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad

open Network Network.Flow Finset
open Slot (Mass Room)
open Letter.Period.Magnetic
open Recovery.Letter (Word)
open Symmetry.Cube (Cover probe permutes)
open scoped Classical

variable {κ A : Type} {F : Frame κ} {m M N n : ℕ} {u v γ ρ : ℝ}
    {η : Wide} {Ω : Type*} {Y : Fan F m M N n u}
    {V : Fin n → Mass F u}

def Runs (Y : Fan F m M N n u) (η : Wide) (V : Fin n → Mass F u)
    (Z : Tests Ω A (Mass F u) m) (ρ : ℝ) : Prop :=
  ∀ a c s, Span Y.bin M N a c s → Margin Y.bin N (univ.erase Y.k) a c s →
    Y.k ∉ s → a ≤ M → a < c →
    ∃ T : Mass F u →L[ℝ] Mass F u,
      (∀ ω x, Z.read ω a x = Z.read ω c (T x)) ∧
      ∀ x, ρ^c * ‖T x‖ ≤ (fee F η ρ (c-a) * ∏ i ∈ s, Y.attached η V i) * (ρ^a * ‖x‖)

structure Screen (F : Frame κ) (u : ℝ) (Ω : Type*) where
  outside : Ω → Family
  cover : ∀ ω, Symmetry.Cube.Cover F u (outside ω)

namespace Screen

variable (C : Screen F u Ω) (h : Room F u η γ) (o : F.Tables)
    (Y : Fan F m M N n u) (w : Width F u v) (hm : 1 ≤ M)
    (V : Fin n → Mass F u) (D : Ω → Word A m → ℝ)

def observe (ω : Ω) := probe h o (C.outside ω)

def tests : Tests Ω A (Mass F u) m where
  row := D
  read ω a := if a = 0 then w.start Y η h.fit.one hm (C.observe h o ω) V
    else Y.observe η h.fit.one (C.observe h o ω) V a

theorem terminal (ω : Ω) :
    (C.tests h o Y w hm V D).read ω N = C.observe h o ω := by
  have hn : N ≠ 0 := Nat.ne_zero_of_lt Y.b.terminal
  simp only [tests,ite_eq_right hn,
    Fan.observe,dite_eq_right Y.b.terminal.not_ge]

theorem runs (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o η.width))
    (hρ : 1 ≤ ρ) : Runs Y η V (C.tests h o Y w hm V D) ρ := by
  intro a c s hs he hk ha hac
  have ht (ω) : Initial.Tested (C.observe h o ω) := ⟨_,fun _ => rfl⟩
  have hp (ω) := permutes h o (C.cover ω) hi
  have hc : c ≠ 0 := Nat.ne_zero_of_lt hac
  by_cases h₀ : a = 0
  · subst a
    refine ⟨w.attach Y hs hk hm hac η h.fit.one V,fun ω x => ?_,?_⟩
    · simp only [tests,ite_true,ite_eq_right hc]
      exact w.regroup_read Y hs hk hm hac η h.fit.one he (ht ω) (hp ω) V x
    simpa only [Nat.sub_zero] using w.weighted Y hs hk hm hac η h.fit.one V hρ
  refine ⟨Y.attach hs hk ha η h.fit.one V,fun ω x => ?_,Y.weighted hs hk ha η h.fit.one V hρ⟩
  simp only [tests,ite_eq_right h₀,ite_eq_right hc]
  exact Y.regroup_read hs hk ha η h.fit.one (C.observe h o ω) he (ht ω) (hp ω) V x

end Screen
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad
end
