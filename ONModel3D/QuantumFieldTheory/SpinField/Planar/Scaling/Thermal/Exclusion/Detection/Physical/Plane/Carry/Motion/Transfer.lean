module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Motion.Clearance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Motion.Round

/-! The angular reading and both kernels remain on the original
paired filter. Encode only for applying the stress contour. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn.Flux.Axis

open Filter MeasureTheory StatisticalMechanics Critical Uniqueness QFTInfra.Foundation
open Wall.Separation Wall.Separation.Patch
open Wall.Separation.Patch.Analytic
open Stress.Fixed renaming Observable → Probe

open scoped Topology
local notation "Idx" => ℕ × ℕ
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {t w s e d C : ℝ} {W X Y : Idx → Probe}
    {L : Ultrafilter Idx} {U : Ultrafilter ℕ} {T : Fin 3 → ℕ → Probe}

variable (hl : (L : Filter Idx) ≤ atTop.curry (U : Filter ℕ)) (hu : (U : Filter ℕ) ≤ atTop)
include hl hu

theorem reprice (hx : Walk.Priced (atTop.curry (U : Filter ℕ)) (u ∘ Prod.snd) X) :
    Walk.Priced (line L : Filter ℕ) (u ∘ index) (X ∘ Nat.unpair) := by
  obtain ⟨q,B,hB,hh⟩ := hx
  refine ⟨q,B,hB,fun a ha ha' => ?_⟩
  exact recover hl hu (F := fun n z =>
    Stress.Fixed.IsBoundedObservable (X z) ∧ DependsOn (X z) (box ⌊a*u n⌋₊ : Set Site) ∧
    a^q * Stress.Fixed.prediction (X z) ⌊a*u n⌋₊ ≤ B) ((hh a ha ha').filter_mono hl)

theorem reindex_pair (x y : ℕ → ℤ) :
    Tendsto (pair (W ∘ Nat.unpair) (X ∘ Nat.unpair) (Y ∘ Nat.unpair)
      (x ∘ index) (y ∘ index)) (line L : Filter ℕ) (𝓝 0) ↔
    Tendsto (pair W X Y (x ∘ Prod.snd) (y ∘ Prod.snd)) (L : Filter Idx) (𝓝 0) := by
  rw [line,Ultrafilter.coe_map,tendsto_map'_iff]
  apply tendsto_congr'
  filter_upwards [same hl hu] with z hz
  simp only [Function.comp_apply,pair,hz,
    show Nat.unpair (Nat.pairEquiv z) = z from Nat.pairEquiv.symm_apply_apply _]

theorem transfer (h : Realizes ν S p u Q) (hc : Contour (line L) (u ∘ index) T C)
    (ht : 0 < t) (hw : 0 < w) (he : 0 < e) (he' : e ≤ t) (hdt : t < d)
    {O : ℕ → Set Site}
    (ho : ∀ᶠ n in atTop, O n ⊆ wall h t w s n ∪ Collar.table h (openWall t w) n)
    (hv : ∀ i, Valid (W i)) (hd : ∀ i, DependsOn (W i) (O i.2))
    (hx : Walk.Priced (atTop.curry (U : Filter ℕ)) (u ∘ Prod.snd) X)
    (hy : Walk.Priced (atTop.curry (U : Filter ℕ)) (u ∘ Prod.snd) Y)
    (hstart : ∀ a ∈ Set.Ioo t (t+e), ∀ b ∈ Set.Ioo (t-e) t,
      Tendsto (pair W X Y (high u d b a ∘ Prod.snd) (bottom u a b ∘ Prod.snd))
        (L : Filter Idx) (𝓝 0)) :
    Tendsto (pair W X Y ((fun n => ⌊d*u n⌋) ∘ Prod.snd) ((fun _ => 0) ∘ Prod.snd))
      (L : Filter Idx) (𝓝 0) := by
  have path : Path (line L) (u ∘ index) (W ∘ Nat.unpair) (X ∘ Nat.unpair) (Y ∘ Nat.unpair) t :=
    ⟨(h.strict.tendsto_atTop.comp index_top).mono_left (line_top hl hu),
      fun i => ⟨(hv _).1,(hv _).abs⟩,reprice hl hu hx,reprice hl hu hy,
      free_path h ht hw hl hu ho hd⟩
  refine (reindex_pair hl hu _ _).mp (path.finish hc ht he he' hdt ?_)
  intro a ha b hb
  exact (reindex_pair hl hu (high u d b a) (bottom u a b)).mpr (hstart a ha b hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn.Flux.Axis
end
