module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Offset.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Countable

/-! Two-sided depth along visits of the probe-normalized magnetic law.
Every cell is tested throughout its real time interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth

open Asymptotics Critical Filter MeasureTheory NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {H : ℝ → ℝ} {s₀ ℓ β : ℝ}
    {V : Set (FieldLaw 2)} {P : ℕ → Prop}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hℓ : 0 < ℓ) (hβ : 0 < β) (hb : β < 1) (hH : Envelope H ℓ)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))

/-- The filter in the local drift criterion, with the mesh phase retained. -/
abbrev visit (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (Q : FieldLaw 2) (s₀ ℓ : ℝ) : Filter ℕ :=
  atTop ⊓ comap (fun n => law ν S (probeUnit ν S p) (mesh s₀ ℓ n)) (𝓝 Q)

abbrev cell (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (V : Set (FieldLaw 2)) (s₀ ℓ : ℝ) : ℕ → Prop :=
  good (fun t => law ν S (probeUnit ν S p) (spacing t)) V s₀ ℓ

include hν hS hp hℓ hβ hH hv

theorem visits (hV : V ∈ 𝓝 Q) :
    ∀ᶠ n in visit ν S p Q s₀ ℓ, cell ν S p V s₀ ℓ n := by
  have : (visit ν S p Q s₀ ℓ).IsCountablyGenerated :=
    probe_visit_countablyGenerated hν hS hp (vanishing_mesh _ hℓ) _
  by_contra! hf
  obtain ⟨n,hn,he⟩ := exists_seq_forall_of_frequently hf
  obtain ⟨hn',hQ⟩ := (tendsto_probe_visit_iff hν hS hp (vanishing_mesh _ hℓ)).mp hn
  simp only [cell,good,not_forall] at he
  choose t ht he using he
  have hu : Tendsto (fun i => amount (cost H β s₀ ℓ) (n i) (n i) 0) atTop (𝓝 0) := by
    simpa only [amount,Nat.zero_add,Finset.sum_range_one,start,Function.comp_def] using (hH.tendsto_cost s₀ hℓ hβ).comp hn'
  have hf := transfer hν hS hp hℓ hβ hH hv hn' hn' (fun _ => Nat.zero_le _) hQ hu
    (t := t) (by simpa only [start] using ht)
  obtain ⟨i,hi⟩ := (hf.1.eventually_mem hV).exists
  exact he i hi

include hb in
/-- All the data for a visit can be fixed on one mesh, before selecting
the sequence. In particular the depth need not be adjusted separately
for visits with different relative speeds. -/
theorem Interior.probe (h : Interior (visit ν S p Q s₀ ℓ) (cost H β s₀ ℓ) P)
    (hP : ∀ᶠ n in visit ν S p Q s₀ ℓ, P n) :
    Meet.window (cost H β s₀ ℓ) =o[visit ν S p Q s₀ ℓ] fun n => (reach P n : ℝ) := by
  have : (visit ν S p Q s₀ ℓ).IsCountablyGenerated :=
    probe_visit_countablyGenerated hν hS hp (vanishing_mesh _ hℓ) _
  have hw : Meet.PositiveScale atTop (cost H β s₀ ℓ) :=
    ⟨Eventually.of_forall fun _ => add_pos_of_nonneg_of_pos (hH.nonneg _) (error_pos _ _),
      hH.tendsto_cost s₀ hℓ hβ⟩
  refine h.room hw (hH.cost_nonneg _ _) (hH.near_cost s₀ hℓ hβ hb) inf_le_left ?_
    hP (hH.window_nat s₀ hℓ hβ hb)
  intro n m j hn hm hj hcost
  have he := tendsto_probe_visit_iff hν hS hp (vanishing_mesh s₀ hℓ) (Q := Q)
    (σ := n)
  obtain ⟨hn',hQ⟩ := he.mp hn
  refine (tendsto_probe_visit_iff hν hS hp (vanishing_mesh s₀ hℓ)).mpr
    ⟨reached_top hn' hm hj,?_⟩
  exact transfer hν hS hp hℓ hβ hH hv hn' hm hj hQ hcost
    (fun _ => ⟨le_rfl, le_add_of_nonneg_right hℓ.le⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth
end
