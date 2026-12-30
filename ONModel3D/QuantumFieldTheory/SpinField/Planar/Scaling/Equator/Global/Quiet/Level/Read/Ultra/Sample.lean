module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Ultra.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Actual.Screened
import Mathlib.Tactic.Positivity

/-! Sample a physical comparison on the original lattice. Each
open interior point of the larger partner must be represented,
but the approximating partner may contain additional sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Lift

open Filter MeasureTheory StatisticalMechanics Real Strong
open Equator.Loop.Time
open Light (Index)
open Light.Plane (localNet origin realize)
open NonGaussian (betaChi)
open UniqueCFT.Entropy.PulseWord.Algebra

def picks (s : ℝ) (n : ℕ) (A : Set ℂ) := zone (fun _ => s) A 0 n

def Carries (d l : ℕ) (A D S B : Set ℂ) : Prop :=
  ∀ᶠ s : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
    Nonempty (Open.Cover n d l (picks s n A) (picks s n D) (picks s n S) (picks s n B))

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Tested (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) : Prop :=
  ∀ d : ℕ, ∃ C E : ℝ, 0 < C ∧ 0 < E ∧
    ∀ {l : ℕ} {A D R S B : Set ℂ}, IsOpen A → IsOpen D → IsOpen R → IsOpen B →
      Disjoint D A → Disjoint R A → DualAt M D → DualAt M B →
      R ⊆ S → Carries d l A D S B →
      ∀ t L : ℝ, 1 ≤ t → E*(1+(l:ℝ))+L ≤ t^2 →
      ∀ F, Factor F → F ≤ M A → ∀ Y ∈ (M B).commutant, ∀ K : ℝ, ‖Y‖ < K →
        Mix.gain F (M D) (M R) (Y Ω) ≤
          C*t^3 * ‖Y Ω‖^2 + (3*K)^2 * (C*exp (-L))

theorem Tested.congr {Ω : H} {M N : Set ℂ → VonNeumannAlgebra H}
    (h : Tested Ω N) (he : ∀ {D}, IsOpen D → M D = N D) : Tested Ω M := by
  intro d
  obtain ⟨C,E,hC,hE,h⟩ := h d
  refine ⟨C,E,hC,hE,?_⟩
  intro l A D R S B ha hd hr hb hda hra hD hB hS hc t L ht hL
  rw [DualAt,he hd,he isClosed_closure.isOpen_compl] at hD
  rw [DualAt,he hb,he isClosed_closure.isOpen_compl] at hB
  simp only [he ha,he hb,he hd,he hr]
  exact h ha hd hr hb hda hra hD hB hS hc t L ht hL

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {U : Ultrafilter ℕ} {V : Ultrafilter Index} {s : ℕ → ℝ}
    {hν : IsFreeBoundaryState betaChi ν} {hV : (V : Filter Index) ≤ Light.mesh U}
    {hs : Tendsto s U atTop}

theorem tested (he : Lower.Surface.ExteriorTest hν hV hs) :
    Tested (origin hν hV hs) (localNet hν hV hs) := by
  intro d
  obtain ⟨C,E,hC,hE,h⟩ := Open.control d
  refine ⟨C,E,hC,hE,?_⟩
  intro l A D R S B ha hd hr hb hda hra hD hB hS hc t L ht hL F hf hF Y hy K hK
  have hm := matches_zone he hb hB (Set.Subset.refl _) subset_closure
  have hu := matches_zone he hd hD (Set.Subset.refl _) subset_closure
  have hv : Local (realize hν hV hs) (localNet hν hV hs R) (sampled (zone s S)) :=
    local_patch he hr (.of_forall (zone_sub _ _))
      (.of_forall fun _ _ hi hx => mem_zone.mpr ⟨hi,hS hx⟩)
  refine transfer (C := C*t^3) (mesh_digits hV) (local_zone he ha) hu hv hm.outside hf hF
    ((he.apart ha hda).mono le_rfl hF) ((he.apart ha hra).mono le_rfl hF)
    (Light.Plane.realize_origin hν hV hs).symm (fun _ => Light.Wave.norm_full _ _)
    (by positivity : 0 ≤ C*exp (-L)) ?_ hy hK
  apply Filter.Eventually.filter_mono hV
  rw [Light.eventually_mesh]
  filter_upwards [hs.eventually hc] with i hi
  filter_upwards [hi] with n hn
  obtain ⟨g⟩ := hn
  filter_upwards [h g t L ht hL] with k hk
  rw [sampled_eq (P := zone s A) (i,n,k) (zone_layer ..),
    sampled_eq (P := zone s D) (i,n,k) (zone_layer ..),
    sampled_eq (P := zone s S) (i,n,k) (zone_layer ..),
    sampled_eq (P := zone s B) (i,n,k) (zone_layer ..)]
  exact hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Lift
end
