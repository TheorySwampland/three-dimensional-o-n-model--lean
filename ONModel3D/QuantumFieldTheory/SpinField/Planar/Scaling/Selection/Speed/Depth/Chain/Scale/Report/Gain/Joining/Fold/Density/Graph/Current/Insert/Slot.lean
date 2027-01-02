module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Insert.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Budget
import Mathlib.Tactic.Positivity

/-! The full insertion table has a reference time and an independent relative shell time. It is indexed by the original color, including when the physical marginal space is empty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Insert

open Filter Finset Network
open Network.Flow (Frame Wide Tuning Hulled)
open Network.Flow.Joint.Change (solution)
open Network.Flow.Joint.Density (solution_rates unknown_form)
open scoped Classical Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5100

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {F : Frame κ}
    {o : F.Tables} {N : Tuning κ} {r : ℕ} {V : Flow.Family → ℝ}
    (s : F.Solvable ι N r o V) {α u : Wide} {τ : ℝ}
variable {δ ε ρ : ℝ}
open Real (exp)
open Time (Margin)

abbrev Slot (ι : Type) := ℤ × ℤ × Hulled × ι

def pay (F : Frame κ) (ρ ε : ℝ) (a : ℤ) (p : Hulled) :=
  ρ^a.natAbs * exp (-(ε*Time.extent F p))

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem pay_le (F : Frame κ) (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (hε : 0 < ε) (a : ℤ) (p : Hulled) :
    |pay F ρ ε a p| ≤ 1 := by
  have he : 0 ≤ Time.extent F p := Time.height_nonneg _ _
  rw [pay,abs_of_pos (mul_pos (pow_pos hρ.1 _) (Real.exp_pos _))]
  exact (mul_le_of_le_one_right (pow_pos hρ.1 _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hε.le he)))).trans
    (pow_le_one₀ hρ.1.le hρ.2.le)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [DiscreteMeasurableSpace ι] in
theorem measurable_pay (F : Frame κ) (ρ ε : ℝ) (ι : Type) [MeasurableSpace ι] :
    Measurable (fun b : Slot ι => pay F ρ ε b.1 b.2.2.1) :=
  ((measurable_of_countable (fun a : ℤ => ρ^a.natAbs)).comp measurable_fst).mul
    ((measurable_const.mul ((Time.measurable_extent F).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))).neg.exp)

def table (F : Frame κ) (α : Wide) (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (hε : 0 < ε)
    (D : ι → Time.Slots (Frame.Place 1)) : Table.Map (Slot ι) := by
  let f := fun b : Slot ι => (α,b.2.1,b.2.2.1.1,b.2.2.1.2,(0 : Fin 1))
  have hp : Measurable (fun b : Slot ι => b.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hf : Measurable f := measurable_const.prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.comp hp).prodMk ((measurable_snd.comp hp).prodMk measurable_const)))
  have hg : Measurable (fun b : ι × (Wide × ℤ × Frame.Place 1) => D b.1 b.2) :=
    measurable_from_prod_countable_right fun i => Table.measurable (D i)
  refine Table.ofBound (fun b => pay F ρ ε b.1 b.2.2.1 * D b.2.2.2 (f b))
    ((measurable_pay F ρ ε ι).mul
      (hg.comp ((measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk hf))) ‖D‖ ?_
  intro b
  rw [norm_mul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pay_le F hρ hε _ _)).trans
    ((Table.norm_eval_le _ _).trans (norm_le_pi_norm D _))

def sample (h : Margin F δ) (α : Wide) (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (hε : 0 < ε)
    (z : Table.Map F.Tone) :=
  table F α hρ hε (fun i => (Time.insertion (charge s i) rfl h.unit h.arm).map (F.put o α.width z))

theorem sample_apply (h : Margin F δ) (α : Wide) (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (hε : 0 < ε)
    (z : Table.Map F.Tone) (a j : ℤ) (p : Hulled) (i : ι) :
    sample s h α hρ hε z (a,j,p,i) = pay F ρ ε a p *
      (Time.insertion (charge s i) rfl h.unit h.arm).map (F.put o α.width z) (α,j,p.1,p.2,0) := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Insert
end
