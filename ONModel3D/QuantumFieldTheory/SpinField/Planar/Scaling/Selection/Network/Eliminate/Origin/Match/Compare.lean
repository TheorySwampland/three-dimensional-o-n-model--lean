module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match.Belt

/-! During a rooted exploration the auxiliary bond observations
are never inspected. The block score may thus be read on the actual
free annulus after resetting all omitted spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match

open Filter MeasureTheory NonGaussian StatisticalMechanics PhaseDiagram
open QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open scoped Topology InnerProductSpace

open Root
open Stress.Fixed.Gap.Report (holeWeight holeWeight_pos holeWeight_support Test)
open Posterior
open StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)

local notation "Config" => SpinConfiguration 2

open Height.Distance (Profile)

variable {I : Type} [Fintype I] {L n s : ℕ}
    {N : Nets} {W : Grid.Window} {ν : Grid.Law} {r : ℕ}
    {ω : Nets.Sample} {b : Bool} {j : I → Nets.Label}
    {A : Site → Finset I} {S : Height.Distance.Profile → I × Fin 2 → Observable}

variable (d : Block.Display N W ν r ω b j 0 L n (bad n) A S)

theorem near_three {v : Site} :
    Block.ball 0 L v 3 ⊆ Block.ball 0 L v 4 := by
  intro x hx
  rw [Block.mem_ball,Block.mem_move_box] at hx ⊢
  exact hx.trans (by norm_num)

def augmented (h : Belt L n s) (u : Profile) (y : I × Fin 2 → ℝ) :
    Probe.Score (Block.spins 0 L) (Block.interior n)
      (Block.conditional 0 L (extended (box (s/2)) (S u))
        (extended_measurable _ _ (d.fixed u)) (fixed (box (s/2)) y)) :=
  Block.score 0 L (Block.interior n) (bad n) (extended (box (s/2)) (S u))
    (extended_measurable _ _ (d.fixed u)) (fixed (box (s/2)) y)
    (fun v => Block.kept N W ν r ω b j (A v) u)
    (fun v => Block.kept_measurable N W ν r ω b j (A v) u) (fun _ => y)
    (fun _ hv hb => (d.coverage _ hv hb).local_window W ν u)
    (fun v hv hb J hJ =>
      (extended_same _ _ y (d.fixed u)
        ((h.ball_disjoint v (Finset.mem_sdiff.mpr ⟨hv,hb⟩)).mono_left near_three) J hJ).trans
        (d.same hv hb u y J hJ))

/-- Omit scores in the central box, which no admissible rooted tree
can reach. These are the scores charged to the original experiment. -/
def visible (u : Profile) (y : I × Fin 2 → ℝ) (v : Site) : Observable :=
  if v ∈ good n then (d.rate u y).score v else 0

include d in
theorem visible_reset (h : Belt L n s) (u : Profile) (y : I × Fin 2 → ℝ)
    {v : Site} (hb : v ∉ bad n) (σ : Config) :
    (augmented d h u y).score v σ = visible d u y v (reset (annulus 256 s) σ) := by
  by_cases hv : v ∈ Block.interior n
  · have hv' : v ∈ good n := Finset.mem_sdiff.mpr ⟨hv,hb⟩
    rw [visible,ite_eq_left hv']
    apply (d.rate u y).known
    intro a ha x hx
    have hm : a ∈ move v (box 4) := (Block.mem_move_box ..).mpr (by simpa using ha)
    have hx' : x ∈ Block.ball 0 L v 4 := by
      rw [Block.ball_eq]
      exact Finset.mem_biUnion.mpr ⟨a,hm,hx⟩
    exact (reset_inside σ x (h.ball_subset v hv' hx')).symm
  · have hv' : v ∉ good n := fun hh => hv (Finset.mem_sdiff.mp hh).1
    rw [visible,ite_eq_right hv']
    exact d.rate_zero hv u y σ

set_option maxHeartbeats 800000 in
theorem gap_fixed (h : Belt L n s) (u : Profile) (y : I × Fin 2 → ℝ)
    (hs : ∀ i, DependsOn (S u i) (annulus 256 s : Set Site))
    {f : Observable} {D : ℝ} (hf : Test f D) (hp : ∀ σ, 0 ≤ f σ)
    (hc : ∀ o ∈ Block.shell n, ∀ T : Finset Site, T.card ≤ n → Animal.Rooted o T →
      ∀ σ, Real.exp (2 * ∑ v ∈ T, visible d u y v σ) ≤ f σ) :
    let μ := Heat.post (XY.freeLaw betaChi (annulus 256 s)).toMeasure (table (S u)) 1 y
    Height.Endpoint.gap μ (shell s) (shell (256*s)) ≤
      2 * Real.exp (-(Probe.decay * n)) *
        ((Block.shell n).card * Real.exp Probe.charge + 2 * ∫ σ, f σ ∂μ) := by
  let H := box (s/2)
  let Λ := box (4*256*s)
  let R := annulus 256 s
  let V := Block.region 0 L (Block.interior n)
  let T := extended H (S u)
  let z := fixed H y
  let m := extended_measurable H (S u) (d.fixed u)
  let ρ := Heat.post (Gap.Report.freeLaw Λ).toMeasure (table T) 1 z
  have : IsProbabilityMeasure ρ := Heat.probability_post _ (measurable_table m) one_pos z
  let P := Block.world 0 L T m z (extended_local H (S u) (d.local_row u)) (augmented d h u y)
  have hf' : Test (f ∘ reset R) D := hf.comp (reset_measurable R)
  have hc' : Probe.Covers P (Block.shell n) n (f ∘ reset R) := by
    intro o ho E hE he σ
    have heq : (∑ v ∈ E, P.score v σ) = ∑ v ∈ E, visible d u y v (reset R σ) :=
      Finset.sum_congr rfl fun v hv => visible_reset d h u y
        (Finset.disjoint_left.mp (rooted_disjoint ho hE he) hv) σ
    rw [heq]
    exact hc o ho E hE he _
  have hu : ρ.map (reset R) =
      Heat.post (XY.freeLaw betaChi R).toMeasure (table (S u)) 1 y :=
    posterior_reset h.hole_neighborhood (d.fixed u) hs y
  dsimp only
  rw [← hu,reset_gap h.inner_annulus h.outer_annulus,
    integral_map_of_stronglyMeasurable (reset_measurable _) hf.1.stronglyMeasurable]
  refine Height.Endpoint.gap_le_of_update (μ := ρ) (K := conditioned T m z V)
    (fun ht => conditioned.updates T m z (Gap.Report.free_updates h.interior_neighborhood) ht)
    ?_ hf' ?_
  · intro σ
    filter_upwards [conditioned.fixed T m z V σ] with τ ht x hx
    exact ht x (Finset.disjoint_left.mp h.outer_disjoint hx)
  · intro σ τ g hg hd
    exact (Block.guard n).compare P hf' (fun _ => hp _) hc' σ τ hg
      (Block.uses_iff.mpr (hd.mono (Finset.coe_subset.mpr h.inner)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match
end
