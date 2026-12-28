module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Visible

/-! A fixed finite second point suffices, with no uniform bound on
the number of magnetic windows as this point goes to infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open Delete.Exterior (limits)
open Restriction (joint)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q M : FieldLaw 2} {ι κ : Type*} {l : Filter ι} {m : Filter κ}
  {j : ι → ℕ} {f : ι → Pair} {t d A : ℝ} (h : Realizes ν S p u Q)

def Clear (l : Filter ι) (j : ι → ℕ) (f : ι → Pair) (t : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ F : Decision (Annulus t), ∀ᶠ i in l, F.scoreError h (f i) (j i) < ε

theorem clear_iff [l.NeBot] (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hj : Tendsto j l atTop)
    (hm : Tendsto (fun i => joint h t (j i) (f i)) l (𝓝 M.toFiniteMeasure)) :
    Clear h l j f t ↔
    (Q.toMeasure.map (Annulus.read t)).MutuallySingular (M.toMeasure.map (Annulus.read t)) := by
  rw [Decision.singular_iff]
  constructor
  · intro hv ε hε
    obtain ⟨F,hF⟩ := hv _ (half_pos hε)
    exact ⟨F,(le_of_tendsto (F.score_limit h hν hS hj hm)
      (hF.mono fun _ hi => hi.le)).trans_lt (half_lt_self hε)⟩
  · intro hs ε hε
    obtain ⟨F,hF⟩ := hs _ hε
    exact ⟨F,(F.score_limit h hν hS hj hm).eventually_lt_const hF⟩

theorem Decision.support (F : Decision (Annulus t)) (hS : IsRawField S) (n : ℕ) :
    Distance.Ball ⌊(2*t+1) * u n⌋₊ (fun σ => 1 - F.lattice h n σ) := by
  refine ⟨measurable_const.sub (F.continuous_lattice h hS n).measurable,?_,fun σ =>
    ⟨sub_nonneg.mpr (F.lattice_bound h n σ).2,sub_le_self _ (F.lattice_bound h n σ).1⟩⟩
  intro σ τ he
  have hz (x : Site) (hx : x ∈ sites t (u n)) : σ x = τ x := by
    apply he
    apply mem_box_norm.mpr
    have hn : (1:ℝ) ≤ u n := by exact_mod_cast h.pos n
    have ha := Nat.lt_floor_add_one ((2*t+1) * u n)
    linarith only [ha,hn,(mem_sites.mp hx).2]
  have hh : Restriction.vector h t n σ = Restriction.vector h t n τ := by
    exact congrArg (Critical.assemble (N := 2)) (funext fun a =>
      (Restriction.column_single h t n a).2 σ τ fun x hx => by rw [hz x hx])
  change 1 - F.lattice h n σ = 1 - F.lattice h n τ
  rw [← F.clipped h hS,← F.clipped h hS,hh]

variable {P : ℝ × κ × ι → Pair}

/-- Choose one sufficiently distant finite point first. Its readout can
then be used at all sufficiently large distances without changing any
window or continuous score. -/
theorem Distance.transfer (hS : IsRawField S) (ht : 0 < t)
    (hu : Uniform l m (u ∘ j) P)
    (hc : ∃ᶠ y : ℝ in atTop, Clear h (m.curry l) (fun z => j z.2) (fun z => P (y,z)) t) :
    Clear h (limits l m) (fun z => j z.2.2) P t := by
  intro ε hε
  obtain ⟨y,hy,hc'⟩ := (hc.and_eventually
    (hu (2*t+1) (by positivity) _ (half_pos hε))).exists
  obtain ⟨F,hF⟩ := hy _ (half_pos hε)
  refine ⟨F,eventually_curry_iff.mpr ?_⟩
  filter_upwards [hc'] with y' hy'
  filter_upwards [hF,hy'] with z hz hd
  have he := (abs_le.mp (hd _ (F.support h hS (j z.2)))).1
  unfold Decision.scoreError at hz ⊢
  linarith! only [hz,he]

section Magnetic

variable {I J : Type} {L : Filter I} {R : Filter J}
  {i : I → ℕ} {Y : ℝ × J × I → Pair}

theorem Distance.magnetic (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hi : Tendsto i L atTop) (hw : Current.BoundedTwist)
    (hb : SourceBounds (limits L R) (fun z => u (i z.2.2)) Y d A)
    (hm : Tendsto (fun z => ∫ σ, (Y z).source σ ∂vacuum) (limits L R) (𝓝 1))
    (hu : Uniform L R (u ∘ i) Y)
    (hc : ∀ t > (0:ℝ), ∃ᶠ y : ℝ in atTop,
      Clear h (R.curry L) (fun z => i z.2) (fun z => Y (y,z)) t)
    (U : Ultrafilter (ℝ × J × I)) (hU : (U : Filter _) ≤ limits L R) :
    Exclusion.Magnetic (U : Filter _) (fun z => i z.2.2) Y h := by
  have hj : Tendsto (fun z : ℝ × J × I => i z.2.2) (limits L R) atTop :=
    Delete.Exterior.lift hi
  apply Restriction.magnetic h hν hS hp hj hw hb hm U hU
  intro t ht M hM
  apply (clear_iff h hν hS (hj.mono_left hU) hM).mp
  intro ε hε
  obtain ⟨F,hF⟩ := transfer h hS ht hu (hc t ht) ε hε
  exact ⟨F,hF.filter_mono hU⟩

end Magnetic
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation
