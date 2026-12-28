module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! A compact parameter space for a fixed number of local legs, with
all distance weights retained. The positive cutoff keeps every pair
away from the contact locus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Arrangement

open Critical Collision Filter Set Metric
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point Config)
open scoped Topology

abbrev Coordinates (n : ℕ) := Config 2 (2*n+2) × (Fin (2*n+2) → ℝ)

variable {N n : ℕ} {s : ℝ} {z : Coordinates n}

structure Valid (N : ℕ) (s : ℝ) (z : Coordinates n) : Prop where
  bounds : ∀ i, z.2 i ∈ Icc (s ^ (-(N:ℝ))) 1
  separated : ∀ i j, i ≠ j → z.2 i ≤ dist (z.1 i) (z.1 j)
  left : z.2 0 = 1
  right : z.2 1 = 1
  localBall : ∀ i, radius (Sign.tail z.1 i) ≤ N+1
  first : radius (z.1 0) ∈ Icc (s/(N+1)) (s*(N+1))
  second : radius (z.1 1) ∈ Icc (s/(N+1)) (s*(N+1))
  gap : radius (z.1 0 - z.1 1) ∈ Icc (s/(N+1)) (s*(N+1))

def locus (N n : ℕ) (s : ℝ) : Set (Coordinates n) := {z | Valid N s z}

theorem Valid.distances (hv : Valid N s z) (hs : 0 < s) : Component.Distances z.1 z.2 :=
  ⟨fun i => ⟨(Real.rpow_pos_of_pos hs _).trans_le (hv.bounds i).1,(hv.bounds i).2⟩,hv.separated⟩

theorem closed (N n : ℕ) (s : ℝ) : IsClosed (locus N n s) := by
  refine isClosed_iff_forall_filter.mpr fun z l _ hl ht => ?_
  have hv : ∀ᶠ w in l, Valid N s w := le_principal_iff.mp hl
  have hx (i : Fin (2*n+2)) : Tendsto (fun w : Coordinates n => w.1 i) l (𝓝 (z.1 i)) :=
    (((continuous_apply i).comp continuous_fst).tendsto z).mono_left ht
  have hd (i : Fin (2*n+2)) : Tendsto (fun w : Coordinates n => w.2 i) l (𝓝 (z.2 i)) :=
    (((continuous_apply i).comp continuous_snd).tendsto z).mono_left ht
  have hr (i : Fin (2*n+2)) := (radius_continuous.tendsto _).comp (hx i)
  exact ⟨fun i => isClosed_Icc.mem_of_tendsto (hd i) (hv.mono fun _ h => h.bounds i),
    fun i j hij => le_of_tendsto_of_tendsto (hd i) ((hx i).dist (hx j))
      (hv.mono fun _ h => h.separated i j hij),
    tendsto_nhds_unique_of_eventuallyEq (hd 0) tendsto_const_nhds (hv.mono fun _ h => h.left),
    tendsto_nhds_unique_of_eventuallyEq (hd 1) tendsto_const_nhds (hv.mono fun _ h => h.right),
    fun i => le_of_tendsto (hr i.succ.succ) (hv.mono fun _ h => h.localBall i),
    isClosed_Icc.mem_of_tendsto (hr 0) (hv.mono fun _ h => h.first),
    isClosed_Icc.mem_of_tendsto (hr 1) (hv.mono fun _ h => h.second),
    isClosed_Icc.mem_of_tendsto ((radius_continuous.tendsto _).comp ((hx 0).sub (hx 1)))
      (hv.mono fun _ h => h.gap)⟩

theorem compact (N n : ℕ) (s : ℝ) : IsCompact (locus N n s) := by
  let R := max ((N:ℝ)+1) (s*(N+1))
  have hx : IsCompact {x : Config 2 (2*n+2) | ∀ i, x i ∈ closedBall 0 R} :=
    isCompact_pi_infinite (fun _ => isCompact_closedBall _ _)
  have hd : IsCompact {d : Fin (2*n+2) → ℝ | ∀ i, d i ∈ Icc (s ^ (-(N:ℝ))) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  refine (hx.prod hd).of_isClosed_subset (closed N n s) ?_
  intro z hz
  change Valid N s z at hz
  refine ⟨fun i => ?_,hz.bounds⟩
  rw [mem_closedBall,dist_zero_right]
  refine (norm_le_radius _).trans ?_
  induction i using Fin.cases with
  | zero => exact hz.first.2.trans (le_max_right _ _)
  | succ i =>
    induction i using Fin.cases with
    | zero => exact hz.second.2.trans (le_max_right _ _)
    | succ i => exact (hz.localBall i).trans (le_max_left _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Arrangement
