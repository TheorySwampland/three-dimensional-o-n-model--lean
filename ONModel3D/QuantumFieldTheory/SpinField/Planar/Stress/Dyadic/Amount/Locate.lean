module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Translate

/-!
# Restoring the physical location of every report

The old-root and new-root laws agree by stationarity of the score prior.
Reindexing the channels themselves expresses all inputs in a box about
the newly inserted mark. No shift invariance of a finite free cube is
needed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {ω : Sample} {i j : Label}
    {r : ℕ} {S : Finset Label}

theorem weight_local (hj : j ∈ N.cut ω i) (b : Option Posterior.Axis)
    (v : Site) (hv : W.weight ν N.k (N.length j.1) ω.1 (N.height ω j)
      (N.point ω j - embed (N.anchor ω i)) b v ≠ 0) : v ∈ box N.reach := by
  rw [Critical.mem_box_norm, ← Grid.norm_embed]
  refine le_trans ?_ (Nat.le_ceil _)
  have h₁ := W.weight_support N.hk (N.length_four j.1) hv
  have h₂ := (Scaling.Collision.norm_le_radius _).trans (N.mem_cut.mp hj)
  have h₃ := norm_le_norm_sub_add (Grid.embed v) (N.point ω j - embed (N.anchor ω i))
  have h₄ := norm_sub_le_norm_sub_add_norm_sub (N.point ω j) (N.point ω i)
    (embed (N.anchor ω i))
  linarith [N.width_four,N.point_anchor ω i,N.covers j.1]

theorem weight_global (hr : 2 * N.reach ≤ r) (ha : N.anchor ω i ∈ box N.reach)
    (hj : j ∈ N.cut ω i) (b : Option Posterior.Axis)
    (v : Site) (hv : W.weight ν N.k (N.length j.1) ω.1 (N.height ω j)
      (N.point ω j) b v ≠ 0) : v ∈ box r := by
  have h : v - N.anchor ω i ∈ box N.reach := by
    refine N.weight_local W (ν := ν) hj b _ ?_
    rwa [show embed (N.anchor ω i) = Grid.embed (N.anchor ω i) from rfl,
      W.weight_translate,show N.anchor ω i + (v - N.anchor ω i) = v by abel]
  rw [Critical.mem_box_norm] at ha h ⊢
  have h' : 2 * (N.reach : ℝ) ≤ r := by exact_mod_cast hr
  linarith [norm_le_norm_sub_add v (N.anchor ω i)]

theorem channel_global (hr : 2 * N.reach ≤ r) (ha : N.anchor ω i ∈ box N.reach)
    (hj : j ∈ N.cut ω i) (b : Option Posterior.Axis) (a : Fin 2) (σ : SpinConfiguration 2) :
    N.readChannel W ν ω i j b a (moveSpin (N.anchor ω i) σ) =
      W.channel ν r N.k (N.length j.1) ω.1 (N.height ω j) (N.point ω j) b a σ :=
  W.channel_translate (N.weight_global W hr ha hj b) (N.weight_local W hj b) a σ

theorem read_eq (hν : IsFreeBoundaryState betaChi ν) (p : Part)
    (hr : 2 * N.reach ≤ r) (ha : N.anchor ω i ∈ box N.reach) (hs : S ⊆ N.cut ω i)
    (hi : i ∈ S) :
    N.read W ν p ω i S =
      Grid.centered ν (Grid.root ν (N.depth i.1) p (N.located W ν ω i S hi r (N.point ω))) := by
  funext σ
  rw [read,dite_eq_left hi]
  refine Posterior.centered_translate (U := N.table W ν ω i S hi)
    (T := N.located W ν ω i S hi r (N.point ω)) hν (N.anchor ω i) (Equiv.refl ↥S) rfl
    (fun _ => rfl) (fun j a τ => N.channel_global W hr ha (hs j.property) none a τ)
    ?_ (N.depth i.1) p σ
  intro j b a τ
  exact congrArg (fun x : ℝ => N.factor i j b • x)
    (N.channel_global W hr ha (hs j.property) (some b) a τ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
