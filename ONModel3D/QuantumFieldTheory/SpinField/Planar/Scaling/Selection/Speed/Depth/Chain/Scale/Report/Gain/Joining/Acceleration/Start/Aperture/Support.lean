module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.State

/-! Keep remote support in a full mixed cut program. Every open label is either an old leg or a transported inner template leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Network Network.Flow
open Network.Flow.Mark (Book Space word Leg)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Insertion
open Letter.Period.Magnetic.Insertion.Tree.Route (hit)
open Letter.Period.Magnetic.Insertion.Chain (up down any_cut)
open Letter.Period.Magnetic.Insertion.Tree.Route.Remote (count_left count_right count_drop)
open Network.Flow.Room (Cut Proper)
open Finset Filter
open scoped Classical


open Network.Flow.Mark (token word_join)
open Spherical Spherical.Mixed
open Speed.Depth.Radial.Magnetic.Word
open Letter.Period.Magnetic.Insertion.Tree (Branch Template)
open Critical (Spacing)
variable {κ J : Type} [CommRing J] {F : Network.Flow.Frame κ}
    {Ω : Set (Point 2)} {O v w : Family}
local notation "ρ" => QFTInfra.Foundation.radius
local notation "R" => remoteSpace J F Ω O

open Diagram.Forest (children roots)
open Network.Flow.Mark
variable [Fintype κ] [Algebra ℝ J] (b : Book κ) (D : Module.End J (κ → J))
    (L : Space J →ₗ[J] J)
    {s : Diagram.Shape} (r p : Diagram.Data s)
    (o : Diagram.Chain s → Atlas.Space) (z : Atlas.Space)
    {u : Atlas.Space} {q : Sphere} {B : Spacing} {n : ℕ}

omit [Fintype κ] in
theorem remote_front (j : ℕ) (i : κ)
    (h : ∀ x : Point 2, Mixed.Terminal.Close (Book.sphere B q j) x →
      Far F Ω O (Atlas.change u z x)) :
    lift J u z (b.front J (Book.sphere B q j) i) ∈ R := by
  rw [Book.front,map_sum]
  refine Submodule.sum_mem _ fun t _ => ?_
  rw [map_smul,word,map_prod]
  refine Submodule.smul_mem _ _ (remote_product fun k _ => ?_)
  rw [lift_token]
  have hs : Mixed.Terminal.Short (Pattern.direct t.val) :=
    fun j => (t.val.property j).2.le.trans_lt (b.small.trans_lt (by norm_num))
  exact remote_token (h _ (hs.close (Book.sphere B q j) k))

theorem remote_chain {x : Space J} (hx : x ∈ R)
    (hf : ∀ j < n, ∀ x : Point 2, Mixed.Terminal.Close (Book.sphere B q j) x →
      Far F Ω O (Atlas.change u z x)) :
    chain b L D B z u q x n ∈ R := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [chain,project,strips]
    refine Submodule.sub_mem _ (ih fun j hj => hf j (Nat.lt_succ_of_lt hj))
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
    exact remote_front b z n i (hf n (Nat.lt_succ_self _))

local notation "V" => Source.value L (token J ∘ labels b F.ratio r p o z) (Book.key D)

theorem remote_program
    (ha : ∀ i, Far F Ω O (p.1 i).1)
    (hc : ∀ i j, j ≤ s.2.2 i → ∀ x : Point 2,
      Mixed.Terminal.Close (Book.sphere F.ratio (r.2 i) j) x →
      Far F Ω O (Atlas.change (o i) z x)) :
    V ((b.scheme s).program F.protect F.ratio.val p) ∈ R := by
  have he (n : ℕ) (i : Diagram.Branch s) :
      V ((b.scheme s).build F.protect F.ratio.val p n i) ∈ R := by
    induction n generalizing i with
    | zero =>
      simp only [Cut.Scheme.build,Source.word,Multiset.map_zero,Multiset.prod_zero]
      exact remote_one
    | succ n ih =>
      cases i with
      | inl i =>
        simp only [Cut.Scheme.build,Cut.Scheme.step,Source.word,Multiset.map_singleton,
          Multiset.prod_singleton]
        exact remote_token (ha i)
      | inr i =>
        rw [Cut.Scheme.build,Cut.Scheme.step,wall,Source.merge]
        exact remote_chain b D L z (remote_product fun i _ => ih i)
          (fun j hj => hc i j (Nat.le_of_lt_succ hj))
  rw [Cut.Scheme.program,Cut.Scheme.branch,Source.merge]
  exact remote_product fun i _ => he _ i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
