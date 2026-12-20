module

public import ONModel3D.StatisticalMechanics.Directional.Incident

/-! Finite regions with separate exterior spins at the ends of the cut
bonds. An ordered pair lists the interior site first. The original
weight is recovered by supplying one configuration on the exterior.
See ising-ii/random.md, lines 95–112. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open Filter
open scoped Topology

open scoped InnerProductSpace

variable {N : ℕ+} {U : Finset Site} {i : Site}

abbrev Boundary (N : ℕ+) := Site × Site → Spin N

def exterior (σ : SpinConfiguration N) : Boundary N := fun p => σ p.2

def pin (b : Boundary N) (i : Site) (s : Spin N) : Boundary N :=
  fun p => if p.2 = i then s else b p

def selected (U : Finset Site) (b : Boundary N) (σ : SpinConfiguration N)
    (i j : Site) : Spin N := if i ∈ U then σ i else b (j,i)

def term (U : Finset Site) (b : Boundary N) (σ : SpinConfiguration N) (e : Site × Fin 3) :=
  ⟪(selected U b σ e.1 (target e)).val,(selected U b σ (target e) e.1).val⟫_ℝ

def energy (U : Finset Site) (b : Boundary N) (σ : SpinConfiguration N) :=
  ∑ e ∈ incidentBonds U, term U b σ e

def outside (U : Finset Site) (i : Site) := adjacent i \ U

def fieldSum (U : Finset Site) (b : Boundary N) (i : Site) (s : Spin N) :=
  ∑ j ∈ outside U i, ⟪s.val,(b (i,j)).val⟫_ℝ

def exposure (U : Finset Site) (b : Boundary N) (i : Site) (σ : SpinConfiguration N) (s : Spin N) :=
  ∑ j ∈ adjacent i, ⟪s.val,(selected U b σ j i).val⟫_ℝ

def residual (U : Finset Site) (b : Boundary N) (i : Site) (σ : SpinConfiguration N) :=
  ∑ e ∈ incidentBonds U \ incidentBonds {i}, term U b σ e

theorem mem_outside {j : Site} : j ∈ outside U i ↔ j ∈ adjacent i ∧ j ∉ U := Finset.mem_sdiff

theorem term_symm (U : Finset Site) (b : Boundary N) (σ : SpinConfiguration N)
    {e : Site × Fin 3} (h : e ∈ incidentBonds {i}) :
    term U b σ e =
      ⟪(selected U b σ i (mate i e)).val,(selected U b σ (mate i e) i).val⟫_ℝ := by
  unfold term
  rcases incident_ends h with h | h
  · rw [h.1,h.2]
  · rw [h.1,h.2, real_inner_comm]

theorem continuous_pin (i : Site) :
    Continuous (fun (p : Boundary N × Spin N) => pin p.1 i p.2) := by
  refine continuous_pi fun q => ?_
  by_cases h : q.2 = i
  · simp only [pin,ite_eq_left h]
    exact continuous_snd
  · simp only [pin,ite_eq_right h]
    exact (continuous_apply q).comp continuous_fst

theorem continuous_selected (U : Finset Site) (i j : Site) :
    Continuous (fun (p : Boundary N × SpinConfiguration N) => selected U p.1 p.2 i j) := by
  by_cases h : i ∈ U
  · simp only [selected,ite_eq_left h]
    exact (continuous_apply i).comp continuous_snd
  · simp only [selected,ite_eq_right h]
    exact (continuous_apply (j,i)).comp continuous_fst

theorem continuous_energy (U : Finset Site) :
    Continuous (Function.uncurry (energy (N := N) U)) :=
  continuous_finsetSum _ fun e _ =>
    (continuous_subtypeVal.comp (continuous_selected U e.1 (target e))).inner (𝕜 := ℝ)
      (continuous_subtypeVal.comp (continuous_selected U (target e) e.1))

theorem energy_depends (U : Finset Site) (b : Boundary N) :
    DependsOn (energy U b) (U : Set Site) := by
  intro σ τ he
  have hs (i j : Site) : selected U b σ i j = selected U b τ i j := by
    by_cases h : i ∈ U
    · rw [selected,selected,ite_eq_left h,ite_eq_left h,he i h]
    · rw [selected,selected,ite_eq_right h,ite_eq_right h]
  exact Finset.sum_congr rfl fun e _ => by rw [term,term,hs,hs]

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
