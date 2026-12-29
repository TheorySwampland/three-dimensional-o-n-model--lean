module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Mask.Pass.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Visit

/-! The one-step estimate with the original rule carries over to
a masked rule at half the error budget. The global part controls
the subsequent marks and the local part survives at the last step. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Mask

open MeasureTheory StatisticalMechanics Critical Filter Layer.Match
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale (State)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open Layer.Band.Tree (one combine extent)
open Layer.Band (Tree)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
    {ν : State} {ψ : RealTest} {f : I → RealTest} {g : J → RealTest}
    {R : Tag.Vector I → Law A} (hR : ∀ a, Continuous fun x => (R x).mass a)
    {e : Tag.Gain} {freq z t η δ : ℝ} {G : ℕ → Prop} {L M m : ℕ}

theorem pass {P : Sensor (A × Tag.Bits) 0 L}
    (h : Tag.Passes ν ψ f R hR e freq g m z t (η/2) δ G)
    (hd : ∀ (i : Site) (σ : Ω),
        ((one P m (update ψ f R e freq g m z t)).output.distance
          (one P m (Tag.update ψ f R e freq g m z t)).output i σ) ≤ η/2)
    (hg : G L) (hp : Stair.Marked ν ψ e.val freq δ P Tag.mark (Tag.average P)) :
    Tag.Match ν η (one P m (update ψ f R e freq g m z t)).output
      (Tag.ideal ν ψ f R hR e freq (combine m L)) := by
  have hh := h hg hp
  let X := (one P m (update ψ f R e freq g m z t)).output
  let Y := (one P m (Tag.update ψ f R e freq g m z t)).output
  let Z := Tag.ideal ν ψ f R hR e freq (combine m L)
  have hcost (ρ : State) (i : Site) (hc : (∫ σ, Y.distance Z i σ ∂ρ.toMeasure) ≤ η/2) :
      (∫ σ, X.distance Z i σ ∂ρ.toMeasure) ≤ η := by
    have hi := (Y.distance_test Z i).integrable ρ.toMeasure
    refine (integral_mono ((X.distance_test Z i).integrable ρ.toMeasure)
      ((integrable_const (η/2)).add hi) (fun σ => ?_)).trans ?_
    · exact (Draw.variation_triangle _ (Y.read σ i) _).trans
        (add_le_add (hd i σ) le_rfl)
    rw [integral_add' (integrable_const _) hi,integral_const,probReal_univ,one_smul]
    exact (add_le_add le_rfl hc).trans_eq (add_halves _)
  exact ⟨fun i => hcost ν i (hh.global i),
    fun V v hv i hi => hcost _ i (hh.localAll V v hv i hi)⟩

private theorem next {P : Sensor (A × Tag.Bits) 0 L} {Q : Sensor (A × Tag.Bits) 0 M}
    (h : Tag.Match ν η (one P m (update ψ f R e freq g m z t)).output
      (Tag.ideal ν ψ f R hR e freq (combine m L)))
    (hm : M = combine m L)
    (hq : ∀ σ, Q.read σ = Tree.push (update ψ f R e freq g m z t) (P.read σ)) :
    Tag.Match ν η Q (Tag.ideal ν ψ f R hR e freq M) := by
  subst M
  have he : Q = (one P m (update ψ f R e freq g m z t)).output := by
    cases Q
    congr 1
    exact funext hq
  rw [he]
  exact h

theorem visit (h : Tag.Passes ν ψ f R hR e freq g m z t (η/2) δ G)
    (hd : ∀ {L : ℕ} (P : Sensor (A × Tag.Bits) 0 L) (i : Site) (σ : Ω),
      ((one P m (update ψ f R e freq g m z t)).output.distance
        (one P m (Tag.update ψ f R e freq g m z t)).output i σ) ≤ η/2)
    (hη : 0 ≤ η) (hδ : η ≤ δ) (n : ℕ) (hv : ∀ k ≤ n, G ((combine m)^[k] L)) :
    Tag.Match ν η (Tree.iterate (update ψ f R e freq g m z t)
      (Tag.ideal ν ψ f R hR e freq L) n).output
      (Tag.ideal ν ψ f R hR e freq (combine (extent m n) L)) := by
  let P := Tag.ideal ν ψ f R hR e freq L
  let U := update ψ f R e freq g m z t
  induction n with
  | zero => exact pass hR h (hd P) (hv 0 le_rfl) (Tag.ideal_marked ν ψ f R hR e freq L (hη.trans hδ))
  | succ n ih =>
    let Q := (Tree.iterate U P n).output
    have hq := updated ψ f R e freq g m z t (Tag.ideal_calibrated ν ψ f R hR e freq L).aligned n
    have hy := ih (fun k hk => hv k (Nat.le_succ_of_le hk))
    have ha := (Tag.ideal_calibrated ν ψ f R hR e freq _).marked hq ((hy.global 0).trans hδ)
    have hg : G (combine (extent m n) L) := by
      rw [Tag.extent_eq]
      exact hv (n+1) le_rfl
    refine next hR (pass hR h (hd Q) hg ha) (Tree.combine_assoc ..) (fun σ => ?_)
    change (Tree.iterate U P (n+1)).output.read σ = Tree.push U ((Tree.iterate U P n).output.read σ)
    rw [Tree.iterate_read,Tree.iterate_read,Function.iterate_succ_apply' _ (n+1)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Mask
