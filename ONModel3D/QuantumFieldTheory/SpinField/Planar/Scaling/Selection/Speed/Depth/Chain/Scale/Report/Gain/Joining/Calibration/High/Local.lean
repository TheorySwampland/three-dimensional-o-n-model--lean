module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply

/-! At a fixed parent width there are only finitely many possible gap
lengths. Analyticity of the forward graph on the entire input space
then preserves the bound on the reference high kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Critical Network Network.Flow Network.Flow.Slot Filter Finset
open Network.Eliminate (low)
open Network.Flow.Joint.Change (exterior exterior_analytic)
open scoped Topology Ring

variable {E V X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem renewal_analytic (A : ℕ → E →L[ℝ] E) (F : V →L[ℝ] E)
    {D : X → V →L[ℝ] V} {r : X → E →L[ℝ] V} {x : X}
    (hD : AnalyticAt ℝ D x) (hr : AnalyticAt ℝ r x) (n : ℕ) :
    AnalyticAt ℝ (fun y => renewal A F (D y) (r y) n) x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp only [renewal]; exact analyticAt_const
    | succ n =>
      simp only [renewal]
      exact analyticAt_const.add (Finset.analyticAt_fun_sum _ fun j _ =>
        analytic_comp analyticAt_const (analytic_comp analyticAt_const (analytic_comp hD
          (analytic_comp hr (ih (n-j) (by omega))))))

namespace Supply

variable {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} (Y : Supply κ Q Δ p d u η)

local notation "W" => Table.Map Y.F.Tone

def base := Y.F.slice Y.o η.width

def gram (v : W) := atLevel 0 (table Y.m.a Y.o η v)

def arc (n : ℕ) (v : W) :=
  raw Y.h Y.c Y.m.a (Y.gram v)⁻¹ʳ (exterior Y.F Y.h Y.o v) n

theorem gram_base : Y.gram Y.base = Y.m.g.comp Y.m.f := by
  rw [gram,base,← Y.ladder,Y.m.direct]

theorem gram_analytic : AnalyticAt ℝ Y.gram Y.base :=
  ((atLevel 0 : ListTable κ →L[ℝ] Block κ).analyticAt _).comp (table_analytic Y.m.a Y.o η)

theorem arc_base (n : ℕ) : Y.arc n Y.base = Y.m.lift n := by
  rw [arc,Y.gram_base,← Y.m.control.inverse,base,← Y.row]
  rfl

theorem arc_analytic (n : ℕ) : AnalyticAt ℝ (Y.arc n) Y.base := by
  have ht : IsUnit (Y.gram Y.base) := Y.gram_base.symm ▸ Y.m.control.unit
  obtain ⟨v,hv⟩ := ht
  have hi : AnalyticAt ℝ Ring.inverse (Y.gram Y.base) := hv ▸ analyticAt_inverse v
  exact (analyticAt_const (v := ((Y.m.a*Y.F.ratio.val^3)⁻¹)^n)).smul
    (renewal_analytic (fun i => Y.m.a • Y.h.advance i) (Y.c.column η)
      (hi.comp Y.gram_analytic) (exterior_analytic Y.F Y.h Y.o _) n)

theorem close (N : ℕ) : ∀ᶠ v in 𝓝 Y.base, ∀ n ≤ N,
    ‖Y.arc n v - Y.m.lift n‖ ≤ ((Y.m.a*Y.F.ratio.val^3)⁻¹)^n := by
  have hp := mul_pos Y.m.positive Y.h.radius
  have ht (n : ℕ) : Tendsto (fun v => ‖Y.arc n v - Y.m.lift n‖) (𝓝 Y.base) (𝓝 0) := by
    simpa only [Y.arc_base,sub_self,norm_zero] using
      ((Y.arc_analytic n).continuousAt.tendsto.sub_const (Y.m.lift n)).norm
  filter_upwards [(eventually_all_finset (range (N+1))).mpr (fun i _ =>
    (ht i).eventually_le_const (pow_pos (inv_pos.mpr hp) i))] with v hv n hn
  exact hv n (mem_range.mpr (by omega))

end Supply
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end
