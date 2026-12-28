module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Reading.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Marked

/-!
# Separate the spin going to infinity in the chart

At the puncture all the other sites have distinct finite limits.
Permuting the designated site to the first slot gives a word with
the same two fixed labels in its remaining group.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Reading

open Filter MeasureTheory
open Critical NonGaussian Scaling QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_vanishing)
open Tier (Space basis)
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {m k : ℕ} {ι E : Type} {ρ : E → ι} {σ : Fin 2 → ι}
    {Y : ι → PointSource n} {H : PointSource.Collection ι} {l : Fin m → Fin 2}
    {x y : E} {a : Fin m → Space} {Δ : ℝ}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

namespace Cluster

open Motion

variable {p t : Space}

def skip (i : Fin (m+1)) (j : Fin m) : Fin (m+1) := Equiv.swap 0 i j.succ

theorem skip_injective (i : Fin (m+1)) : Function.Injective (skip i) :=
  (Equiv.swap 0 i).injective.comp (Fin.succ_injective m)

theorem skip_ne (i : Fin (m+1)) (j : Fin m) : skip i j ≠ i := by
  intro he
  exact Fin.succ_ne_zero j ((Equiv.swap 0 i).injective (he.trans (Equiv.swap_apply_left 0 i).symm))

def front (i : Fin (m+1)) : Equiv.Perm (Fin (m+3)) :=
  (Equiv.swap 0 1).trans
    ((Equiv.swap (0 : Fin (m+2)).succ (1 : Fin (m+2)).succ).trans
      (Equiv.swap (0 : Fin (m+1)).succ.succ i.succ.succ))

theorem front_order {α : Type} (a b : α) (f : Fin (m+1) → α) (i : Fin (m+1)) :
    (Fin.cons a (Fin.cons b f) : Fin (m+3) → α) ∘ front i =
      Fin.cons (f i) (Fin.cons a (Fin.cons b (f ∘ skip i))) := by
  change (((Fin.cons a (Fin.cons b f) : Fin (m+3) → α) ∘
    Equiv.swap (0 : Fin (m+1)).succ.succ i.succ.succ) ∘
      Equiv.swap (0 : Fin (m+2)).succ (1 : Fin (m+2)).succ) ∘ Equiv.swap 0 1 = _
  have hs {u : ℕ} (x y : α) (z : Fin u → α) :
      Fin.cons x (Fin.cons y z) ∘ Equiv.swap 0 1 = Fin.cons y (Fin.cons x z) :=
    Matrix.cons_cons_comp_swap_zero_one x y z
  rw [WardFlux.swap_cons, WardFlux.swap_cons, WardFlux.swap_cons,
    WardFlux.permute_mark i f, hs, hs]
  rfl

theorem admissible_near (ha : Motion.Admissible p a) (t₀ : Space) :
    ∀ᶠ t in 𝓝[≠] t₀, Motion.Admissible p (translated a t) := by
  have hh (v : Space) : ∀ᶠ t in 𝓝[≠] t₀, t ≠ v := by
    rcases eq_or_ne t₀ v with rfl | h
    · exact self_mem_nhdsWithin
    exact eventually_ne_nhdsWithin h
  filter_upwards [eventually_all.mpr (fun i => hh (-a i)),
    eventually_all.mpr (fun i => hh (-p-a i))] with t h₁ h₂
  refine ⟨fun _ _ he => ha.injective (add_right_cancel he), ?_, ?_⟩
  · intro i he
    exact h₁ i (eq_neg_of_add_eq_zero_right he)
  intro i he
  exact h₂ i (eq_sub_iff_add_eq.mpr ((add_comm t (a i)).trans he))

theorem far_limit (p : Space) (a : Fin m → Space) (i : Fin m) :
    Tendsto (fun t => dist (original p a t i) p) (𝓝[≠] (-p-a i)) atTop := by
  have he (t : Space) : dist (original p a t i) p = (dist t (-p-a i))⁻¹ := by
    rw [original,Function.comp_apply,translated,distance_second,dist_eq_norm]
    congr 2
    abel
  simp_rw [he]
  refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩)
  · have hf : Tendsto (fun t : Space => t) (𝓝[≠] (-p-a i)) (𝓝 (-p-a i)) := nhdsWithin_le_nhds
    simpa only [dist_self] using hf.dist (tendsto_const_nhds (x := -p-a i))
  exact (eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ h => dist_pos.mpr h

variable {a : Fin (m+1) → Space}

theorem others (ha : Motion.Admissible p a) (hg : Generic p a) (i : Fin (m+1)) :
    Motion.Admissible p (translated a (-p-a i) ∘ skip i) := by
  refine ⟨fun _ _ h => skip_injective i (ha.injective (add_right_cancel h)),?_,?_⟩
  · intro j hj
    change a (skip i j) + (-p-a i) = 0 at hj
    apply hg (skip i j) i
    rw [← sub_eq_zero]
    exact Eq.trans (by abel) hj
  intro j hj
  change a (skip i j) + (-p-a i) = -p at hj
  apply skip_ne i j
  apply ha.injective
  rw [← sub_eq_zero]
  exact Eq.trans (by abel) (sub_eq_zero.mpr hj)

def remaining (p : Space) (a : Fin (m+1) → Space) (i : Fin (m+1)) (t : Space) :
    Config 2 (m+2) := place (WithLp.ofLp ∘ original p a t ∘ skip i)

theorem remaining_limit (ha : Motion.Admissible p a) (hg : Generic p a) (i : Fin (m+1)) :
    Tendsto (remaining p a i) (𝓝[≠] (-p-a i)) (𝓝 (remaining p a i (-p-a i))) := by
  let t₀ := -p-a i
  have ht : Tendsto (fun t : Space => t) (𝓝[≠] t₀) (𝓝 t₀) := nhdsWithin_le_nhds
  have hv : Tendsto (fun t => WithLp.ofLp ∘ original p a t ∘ skip i)
      (𝓝[≠] t₀) (𝓝 (WithLp.ofLp ∘ original p a t₀ ∘ skip i)) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    have hn : a (skip i j) + t₀ + p ≠ 0 :=
      fun he => (others ha hg i).pole j (eq_neg_of_add_eq_zero_left he)
    have hu := (tendsto_const_nhds (x := (0:Space))).inversion
      (tendsto_const_nhds (x := (1:ℝ))) ((ht.const_add (a (skip i j))).add_const p) hn
    have hw := ((Tier.turn p).continuous.continuousAt.tendsto.comp hu).const_sub p
    exact ((PiLp.continuous_ofLp 2 _).tendsto _).comp hw
  exact Stencil.tendsto_cons tendsto_const_nhds (Stencil.tendsto_cons tendsto_const_nhds hv)

end Cluster

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Reading
end
