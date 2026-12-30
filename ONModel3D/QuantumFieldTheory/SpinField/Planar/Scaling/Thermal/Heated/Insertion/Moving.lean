module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient.Partition.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Axis.Even
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! Critical words along moving magnetic sites. The limit is common to two
meshes with the same magnetic law and depends only on the limiting
positions, not on the directions of the bonds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition
open Exterior hiding insertion
open Exterior.Coefficient (kernel)
open Reheat.Reconstruction (ends)
open Heat.Sign (coefficient)
open Dose.Cumulant (mean corrected)
open Dose.Forest (thermal continuous_thermal)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {u v : ℕ → ℕ} {hu : ∀ i, 0 < u i} {hv : ∀ i, 0 < v i}
    {k n M : ℕ} {X : Config 2 (k+k)} {Y : Config 2 n} {d : Fin n → Fin 3}

/-- A common limit for all bonds near Y and all magnetic sites near X. -/
def Common (u : ℕ → ℕ) (hu : ∀ i, 0 < u i) (v : ℕ → ℕ) (hv : ∀ i, 0 < v i)
    (X : Config 2 (k+k)) (Y : Config 2 n)
    (A : ∀ R : ℕ, 0 < R → Config 2 (k+k) → (Fin n → LatticeBond) → ℝ) : Prop :=
  ∃ c : ℝ, ∀ d : Fin n → Fin 3, (∀ x w, marks u hu x Y d → Tendsto w atTop (𝓝 X) →
    Tendsto (fun i => A (u i) (hu i) (w i) (x i)) atTop (𝓝 c)) ∧
      ∀ x w, marks v hv x Y d → Tendsto w atTop (𝓝 X) →
        Tendsto (fun i => A (v i) (hv i) (w i) (x i)) atTop (𝓝 c)

namespace Common

variable {A B : ∀ R : ℕ, 0 < R → Config 2 (k+k) → (Fin n → LatticeBond) → ℝ} {I : Type}

theorem const (c : ℝ) : Common u hu v hv X Y (fun _ _ _ _ => c) :=
  ⟨c,fun _ => ⟨fun _ _ _ _ => tendsto_const_nhds,fun _ _ _ _ => tendsto_const_nhds⟩⟩

theorem mul (ha : Common u hu v hv X Y A) (hb : Common u hu v hv X Y B) :
    Common u hu v hv X Y (fun R hr w x => A R hr w x * B R hr w x) := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  exact ⟨a*b,fun d => ⟨fun x w hx hw => ((ha d).1 x w hx hw).mul ((hb d).1 x w hx hw),
    fun x w hx hw => ((ha d).2 x w hx hw).mul ((hb d).2 x w hx hw)⟩⟩

theorem neg (ha : Common u hu v hv X Y A) :
    Common u hu v hv X Y (fun R hr w x => -A R hr w x) := by
  obtain ⟨a,ha⟩ := ha
  exact ⟨-a,fun d => ⟨fun x w hx hw => ((ha d).1 x w hx hw).neg,
    fun x w hx hw => ((ha d).2 x w hx hw).neg⟩⟩

variable {f : I → ∀ R : ℕ, 0 < R → Config 2 (k+k) → (Fin n → LatticeBond) → ℝ}

theorem sum (s : Finset I) (h : ∀ i, Common u hu v hv X Y (f i)) :
    Common u hu v hv X Y (fun R hr w x => ∑ i ∈ s, f i R hr w x) := by
  choose c hc using h
  exact ⟨∑ i ∈ s, c i,fun d => ⟨fun x w hx hw => tendsto_finsetSum s fun i _ => (hc i d).1 x w hx hw,
    fun x w hx hw => tendsto_finsetSum s fun i _ => (hc i d).2 x w hx hw⟩⟩

theorem prod (s : Finset I) (h : ∀ i, Common u hu v hv X Y (f i)) :
    Common u hu v hv X Y (fun R hr w x => ∏ i ∈ s, f i R hr w x) := by
  choose c hc using h
  exact ⟨∏ i ∈ s, c i,fun d => ⟨fun x w hx hw => tendsto_finsetProd s fun i _ => (hc i d).1 x w hx hw,
    fun x w hx hw => tendsto_finsetProd s fun i _ => (hc i d).2 x w hx hw⟩⟩

end Common

private theorem moving_center (hs : StrictMono u) {w : ℕ → Config 2 (k+k)}
    (hw : Tendsto w atTop (𝓝 X)) {x : ℕ → Fin n → LatticeBond} (hx : marks u hu x Y d) :
    Centers u hu (fun i => centersAt u hu (w i) x i) (Sum.elim Y X) := by
  refine tendsto_pi_nhds.mpr ?_
  rintro (j | j)
  · exact tendsto_pi_nhds.mp hx.2 j
  have ha : Tendsto (fun i => (reciprocal (u i) (hu i)).val) atTop (𝓝 0) :=
    vanishing_reciprocal hs hu
  refine (tendsto_pi_nhds.mp hw j).congr_dist (squeeze_zero (fun i => dist_nonneg) (fun i => ?_) ha)
  rw [dist_comm]
  exact rounded_dist (reciprocal (u i) (hu i)) (w i j)

private theorem inside_moving (hν : IsFreeBoundaryState betaChi ν) (hs : StrictMono u)
    {w : ℕ → Config 2 (k+k)} (hw : Tendsto w atTop (𝓝 X)) {x : ℕ → Fin n → LatticeBond}
    (hx : marks u hu x Y d) (hb : ∀ j, ‖Y j‖ < (M:ℝ)+1) {c : (Fin (k+k) → Fin 2) → ℝ}
    (hc : ∀ l, ∀ z, Centers u hu z (Sum.elim Y X) →
      Tendsto (scoreAt ν z (slot ν S p u hu d l)) atTop (𝓝 (c l))) :
    Tendsto (fun i => mixed ν S p M (u i) (hu i) (w i) (x i)) atTop
      (𝓝 (∑ l, coefficient (ends k) l * c l)) := by
  refine (tendsto_finsetSum Finset.univ (fun l _ =>
    (hc l _ (moving_center hs hw hx)).const_mul (coefficient (ends k) l))).congr' ?_
  filter_upwards [hx.inside hb] with i hi
  exact (mixed_eq hν S p hu (w i) i (hx.1 i) hi).symm

private theorem outside_moving (ν : State) (S : LatticeFamily) (p : RealTest)
    (hs : StrictMono u) (w : ℕ → Config 2 (k+k)) {x : ℕ → Fin n → LatticeBond}
    (hx : marks u hu x Y d) {j : Fin n} (hb : (M:ℝ)+1 < ‖Y j‖) :
    Tendsto (fun i => mixed ν S p M (u i) (hu i) (w i) (x i)) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hx.outside hs hb] with i hi
  have hz (σ : SpinConfiguration 2) :
      ∏ l, thermal ν (Unit.T ν) (M+1) (u i) (x i l) σ = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by simp [thermal,hi])
  simp only [mixed,hz,zero_mul,integral_zero]

variable (hν : IsFreeBoundaryState betaChi ν) (hs : StrictMono u) (ht : StrictMono v)
    (hj : Joint ν hS p u hu v hv) (he : Prepared ν hS p u hu v hv) (ho : Axis.Isotropic ν)
    (hm : Spins ν hS p u hu v hv) (hi : Function.Injective X)

include hν hs ht hj he ho hm hi

theorem mixed_common (hY : Function.Injective Y) (hc : ∀ i l, Y i ≠ X l)
    (hb : ∀ i, ‖Y i‖ ≠ (M:ℝ)+1) :
    Common u hu v hv X Y (fun R hr w x => mixed ν S p M R hr w x) := by
  by_cases ha : ∀ j, ‖Y j‖ < (M:ℝ)+1
  · choose c hl using Axis.component_free hν hs ht hj he ho hm hi hY hc
    exact ⟨_,fun d => ⟨fun _ _ hx hw => inside_moving hν hs hw hx ha fun l => (hl l d).1,
      fun _ _ hx hw => inside_moving hν ht hw hx ha fun l => (hl l d).2⟩⟩
  obtain ⟨j,hj'⟩ := not_forall.mp ha
  have hj'' := lt_of_le_of_ne (not_lt.mp hj') (hb j).symm
  exact ⟨0,fun _ => ⟨fun _ w hx _ => outside_moving ν S p hs w hx hj'',
    fun _ w hx _ => outside_moving ν S p ht w hx hj''⟩⟩

theorem subword (hY : Function.Injective Y) (hc : ∀ i l, Y i ≠ X l)
    (hb : ∀ i, ‖Y i‖ ≠ (M:ℝ)+1) (s : Finset (Fin n)) :
    Common u hu v hv X Y (fun R hr w x => ∫ σ, (∏ i ∈ s,
      thermal ν (Unit.T ν) (M+1) R (x i) σ) * Exterior.insertion ν S p R hr w σ ∂ν.toMeasure) := by
  let e := s.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ s))
  obtain ⟨c,h⟩ := mixed_common (M := M) hν hs ht hj he ho hm hi (hY.comp e.injective)
    (fun i => hc (e i)) (fun i => hb (e i))
  have hes : Finset.univ.map e = s := by
    rw [show e = _ from rfl,← Finset.map_map,Finset.map_univ_equiv]
    exact map_block s
  have hr {a : ℕ → ℕ} {ha : ∀ i, 0 < a i} {x : ℕ → Fin n → LatticeBond} {d : Fin n → Fin 3}
      (h : marks a ha x Y d) : marks a ha (fun i => x i ∘ e) (Y ∘ e) (d ∘ e) :=
    ⟨fun i l => h.1 i (e l),tendsto_pi_nhds.mpr fun l => tendsto_pi_nhds.mp h.2 (e l)⟩
  have hq (R : ℕ) (hR : 0 < R) (w : Config 2 (k+k)) (x : Fin n → LatticeBond) :
      (∫ σ, (∏ i ∈ s, thermal ν (Unit.T ν) (M+1) R (x i) σ) *
        Exterior.insertion ν S p R hR w σ ∂ν.toMeasure) = mixed ν S p M R hR w (x ∘ e) := by
    unfold mixed
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [← hes,Finset.prod_map,Function.comp_apply]
  exact ⟨c,fun d => ⟨fun x w hx hw => by simpa only [hq] using (h _).1 _ w (hr hx) hw,
    fun x w hx hw => by simpa only [hq] using (h _).2 _ w (hr hx) hw⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion
end
