module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Limit.Uniform

/-! Compact test sets exhaust all separated configurations. The exhaustion includes the empty word and all signed labels at each fixed arity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Limit

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (Normal)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticePoint translationSite norm_latticePoint_translationSite_sub_le)
open Long.Profile (Selected)
open scoped Topology
variable {α : Type*} {ι : Type} {f : Filter α}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {v : α → ℕ} {X Y : ι → Point 2}
    {x y z : α → ι → Site} {s t δ C η : ℝ} {i : ι} {j k : Fin 3}

open Spatial
variable {β : Type*} {g : Filter β} {h : β → α} {D : ℝ}
variable [Fintype ι] {q : ι → Label}

def window (ι : Type) [Fintype ι] (m : ℕ) : Set (ι → Point 2) :=
  Metric.closedBall 0 m ∩ {X | ∀ i j, i ≠ j → 1 / ((m:ℝ)+1) ≤ dist (X i) (X j)}

theorem window_compact (ι : Type) [Fintype ι] (m : ℕ) : IsCompact (window ι m) := by
  refine (isCompact_closedBall _ _).inter_right ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le continuous_const ((continuous_apply i).dist (continuous_apply j))

theorem window_injective {m : ℕ} (h : X ∈ window ι m) : Function.Injective X := by
  intro i j he
  by_contra hn
  have hh := h.2 i j hn
  rw [he,dist_self] at hh
  exact (by positivity : 0 < 1/((m:ℝ)+1)).not_ge hh

theorem in_window (hi : Function.Injective X) : ∃ m, X ∈ window ι m := by
  obtain ⟨m,h₁,h₂⟩ := ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (dist X 0)).and
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (clear_small hi))).exists
  exact ⟨m,Metric.mem_closedBall.mpr h₁,fun i j hij => (h₂ i j hij).le⟩

theorem reindex {κ : Type} [Fintype κ] (e : κ ≃ ι) (R : ℕ) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (q : ι → Label) (x : ι → Site) :
    kernel ν R (q ∘ e) (x ∘ e) = kernel ν R q x := by
  unfold kernel Harmonic.value product Harmonic.norm scale
  rw [← Equiv.prod_comp e (fun i => Label.atom (x i) (q i)),
    ← Equiv.prod_comp e (fun i => Label.unit _ _ (q i))]
  rfl

theorem test [f.NeBot] (u : Joint ν η f v) (m : ℕ) :
    ∀ᶠ a in f, ∀ n ≤ m, ∀ k ≤ m, ∀ q : Fin n → Label, ∀ X ∈ window (Fin n) k,
      dist (value ν f v q X) (sample ν q (v a) X) < 1/((m:ℝ)+1) := by
  have h (n : ℕ) (k : ℕ) (q : Fin n → Label) := Metric.tendstoUniformlyOn_iff.mp
    (u.uniform q (fun _ => window_injective) (window_compact _ k))
      (1/((m:ℝ)+1)) (by positivity)
  filter_upwards [(eventually_all_finset (Finset.range (m+1))).mpr fun n _ =>
    (eventually_all_finset (Finset.range (m+1))).mpr fun k _ =>
    eventually_all.mpr fun q => h n k q] with a ha n hn k hk
  exact ha n (Finset.mem_range.mpr (by omega)) k (Finset.mem_range.mpr (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Limit
end
