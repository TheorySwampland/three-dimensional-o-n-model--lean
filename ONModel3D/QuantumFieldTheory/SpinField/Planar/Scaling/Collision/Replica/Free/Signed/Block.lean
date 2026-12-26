module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response

/-! Restrict a folded block to any volume covering its labels and
vertical dose. Signed vertical couplings are allowed throughout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open scoped Topology

def localSites (Λ : Finset Site) (p : List Site) : List ↥Λ :=
  (trim Λ (p.map (Prod.mk true))).map Prod.snd

variable {Λ : Finset Site} {v : Dose} {p n : List Site}

theorem cast_localSites (hp : Inside Λ (p.map (Prod.mk true))) :
    cast Λ ((localSites Λ p).map (Prod.mk true)) = p.map (Prod.mk true) := by
  have h := congrArg (List.map (fun i : Bool × Site => (true, i.2))) (cast_trim hp)
  simpa only [cast, localSites, List.map_map, Function.comp_def] using h

theorem finite_block (hv : v.support ⊆ Λ)
    (hp : Inside Λ (p.map (Prod.mk true))) (hn : Inside Λ (n.map (Prod.mk true)))
    {F : Sample ↥Λ → ℝ} {G : Sample Site → ℝ}
    (hF : Continuous F) (he : ∀ s, F (restrict Λ s) = G s) :
    block (XY.freeLaw betaChi Λ) v p n G =
      Response.block (graph Λ) (field Λ v) (localSites Λ p) (localSites Λ n) F := by
  have h := finite_mean Λ (((continuous_word continuous_folded
    ((localSites Λ p).map (Prod.mk true)) ((localSites Λ n).map (Prod.mk true))).mul
      (Replica.continuous_tilt (field Λ v))).mul hF)
  simp only [Pi.mul_apply, word_folded_restrict, cast_localSites hp, cast_localSites hn,
    tilt_restrict hv, he] at h
  exact h

theorem finite_block_one (hv : v.support ⊆ Λ)
    (hp : Inside Λ (p.map (Prod.mk true))) (hn : Inside Λ (n.map (Prod.mk true))) :
    block (XY.freeLaw betaChi Λ) v p n 1 =
      Response.block (graph Λ) (field Λ v) (localSites Λ p) (localSites Λ n) 1 :=
  finite_block hv hp hn continuous_const (fun _ => rfl)

variable {ν : State} (hν : IsFreeBoundaryState betaChi ν) (v : Dose) (p n : List Site)

include hν in
theorem tendsto_block_fixed {F : Sample Site → ℝ} (hF : Continuous F) :
    Tendsto (fun Λ => block (XY.freeLaw betaChi Λ) v p n F) atTop (𝓝 (block ν v p n F)) :=
  tendsto_mean hν (((continuous_word continuous_folded (p.map (Prod.mk true))
    (n.map (Prod.mk true))).mul (continuous_tilt v)).mul hF)

include hν in
theorem block_nonneg : 0 ≤ block ν v p n 1 := by
  apply ge_of_tendsto (tendsto_block_fixed hν v p n (F := 1) continuous_const)
  filter_upwards [eventually_ge_atTop v.support, inside_eventually (p.map (Prod.mk true)),
    inside_eventually (n.map (Prod.mk true))] with Λ hv hp hn
  rw [finite_block_one hv hp hn]
  exact Response.block_nonneg ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free
end
