module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Turn.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Masked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Symmetry.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The cube group and the signed permutations of the colors act on the
lattice spins, on the sites of a table of letters and on the letters.
The ideal reader and the masked reader of the physical chain commute
with this action. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open Critical MeasureTheory NonGaussian Reference Stress
open Letter.Packet.Field.Symmetry (Compatible)
open Meet.Restart (boxUnit)
open Recovery.Layer.Band (Tree.push Tree.child Tree.one)
open Recovery.Layer.Match
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry
open Stress.Fixed.Construction.Mesh.Root (embed Block.center)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

/-- One update of a table of letter laws commutes with the action. -/
theorem push_turn {A : Type} [Fintype A] {m : ℕ} {K : Channel (width m) A} {φ : Group3 →* Equiv.Perm A}
    (hc : Meet.Mixing.Interior K) (hk : Compatible φ K) (g : Group3) {p p' : Site → Law A}
    (hp : ∀ i a, (p' (site g.1 i)).mass (φ g a) = (p i).mass a) (i : Site) (a : A) :
    (Tree.push (Meet.Terminal.rule hc) p' (site g.1 i)).mass (φ g a) =
      (Tree.push (Meet.Terminal.rule hc) p i).mass a := by
  let E := (digit g.1 m).symm.arrowCongr (φ g).symm
  simp only [Tree.push,Law.bind_mass,Law.mean]
  refine Fintype.sum_equiv E _ _ fun w => ?_
  refine congrArg₂ (· * ·) ?_ ?_
  · symm
    refine Fintype.prod_equiv (digit g.1 m) _ _ fun d => ?_
    have he : site g.1 (Tree.child m i d) = Tree.child m (site g.1 i) (digit g.1 m d) := by
      rw [Tree.child,site_add,Meet.Restart.Tagged.Omit.site_mul]
      rfl
    have h₁ := hp (Tree.child m i d) ((φ g).symm (w (digit g.1 m d)))
    rw [he,Equiv.apply_symm_apply] at h₁
    exact h₁.symm
  · have h₁ := hk.rule hc g i w (φ g a)
    rw [Equiv.symm_apply_apply] at h₁
    exact h₁.symm

private theorem point_site (g : Space) (L : ℕ) (x : Site) :
    Stair.point L (site g x) = Recovery.Letter.Restart.Symmetry.point g (Stair.point L x) := by
  rw [Stair.point,Stair.point,embed_site,← point_linear_apply,← point_linear_apply,map_smul]

/-- A magnetic average of the turned spins. -/
private theorem magnetic_turn (g : Group3) (L : ℕ) {w w' : Site → ℝ} (hw : ∀ x, w' (site g.1 x) = w x)
    (j : Fin 2) (τ : Ω) : g.2.sign j * Recovery.Layer.Match.magnetic (box L) w' (g.2.perm j) (turn g τ) = Recovery.Layer.Match.magnetic (box L) w j τ := by
  have hm (w : Site → ℝ) (j : Fin 2) (τ : Ω) : Recovery.Layer.Match.magnetic (box L) w j τ = ∑ x ∈ box L, w x * (τ x).val j := by
    change (∑ x ∈ box L, w x • (τ x).val) j = _
    exact map_sum (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (2:ℕ+)) j) _ _
  rw [hm,hm,Finset.mul_sum]
  symm
  refine Finset.sum_bijective (site g.1) (site g.1).bijective (fun x => site_box g.1 L x) fun x _ => ?_
  have h₁ : (turn g τ (site g.1 x)).val (g.2.perm j) = g.2.sign j * (τ x).val j := by
    change tint g.2 (τ (site g.1⁻¹ (site g.1 x))).val (g.2.perm j) = _
    rw [map_inv,Equiv.Perm.inv_def,Equiv.symm_apply_apply]
    exact tint_apply g.2 _ j
  rw [h₁,hw]
  have h₂ := g.2.sign_sq j
  linear_combination (-(w x*(τ x).val j))*h₂

variable {A : Type} [Fintype A] {q r : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {ρ : Group3 →* Equiv.Perm A}

theorem ideal_turn (ν : ProbabilityMeasure Ω) (hR : ∀ a, Continuous fun x => (R x).mass a) (h : Adapted f R ρ)
    (hψ : Invariant ψ) (e : Tag.Gain) (freq : ℝ) (L : ℕ) (g : Group3) (σ : Ω) (i : Site) (a : A × Tag.Bits) :
    ((Tag.ideal ν ψ f R hR e freq L).read (turn g σ) (site g.1 i)).mass (bits ρ g a) =
      ((Tag.ideal ν ψ f R hR e freq L).read σ i).mass a := by
  let V (σ : Ω) (i : Site) := Stair.readings ν 0 L (Tag.menu ψ f) Prod.snd i σ
  have hV : (Signed.pair (row q r g.1).optionCongr g.2).vector (V (turn g σ) (site g.1 i)) = V σ i := by
    funext k
    rw [Signed.pair_vector]
    have hc : Block.center 0 L (site g.1 i) = site g.1 (Block.center 0 L i) := by
      simp only [Block.center,zero_add]
      exact (Meet.Restart.Tagged.Omit.site_mul g.1 (width L) i).symm
    have hs : StatisticalMechanics.shift (N := 2) (Block.center 0 L (site g.1 i)) (turn g σ) =
        turn g (StatisticalMechanics.shift (Block.center 0 L i) σ) := by
      rw [turn_shift,hc,map_inv,Equiv.Perm.inv_def,Equiv.symm_apply_apply]
    change g.2.sign k.2 * Recovery.Layer.Match.magnetic (box L) (Stair.window ν L (Tag.tests ψ f ((row q r g.1).optionCongr k.1)))
      (g.2.perm k.2) (StatisticalMechanics.shift (Block.center 0 L (site g.1 i)) (turn g σ)) =
        Recovery.Layer.Match.magnetic (box L) (Stair.window ν L (Tag.tests ψ f k.1)) k.2 (StatisticalMechanics.shift (Block.center 0 L i) σ)
    rw [hs]
    refine magnetic_turn g L (fun x => ?_) k.2 _
    rw [Stair.window,Stair.window,point_site]
    refine congrArg₂ (· * ·) rfl ?_
    cases k.1 with
    | none => exact hψ g.1 _
    | some k => exact h.profile g.1 k _
  have hh := (h.tagged g e freq) (V (turn g σ) (site g.1 i)) (bits ρ g a)
  rw [hV,Equiv.symm_apply_apply] at hh
  exact hh.symm

/-- The masked reader of the physical chain, for every mask. -/
theorem masked_turn [MeasurableSpace A] {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {ε d : ℝ} {n₀ : ℕ}
    {e : Tag.Gain} {g : ↥(box n₀) → RealTest} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ) (ha : Adapted f R ρ) (hi : Invariant ψ)
    (hg : Arranged g) (P : ℕ → Prop) (freq : ℝ) (m : ℕ) (z t : ℝ) (L n : ℕ) (u : Group3) (σ : Ω)
    (i : Site) (a : A × Tag.Bits) :
    ((Chain.masked hν hS h hψ P freq g m z t L n).read (turn u σ) (site u.1 i)).mass (bits ρ u a) =
      ((Chain.masked hν hS h hψ P freq g m z t L n).read σ i).mass a := by
  have hb (s : ℕ) := ideal_turn ν h.continuous ha hi e freq s u σ
  induction n generalizing i a with
  | zero =>
    simp only [Chain.masked,Chain.report,Meet.Restart.Tagged.original hν hS h hψ freq]
    exact hb _ i a
  | succ n ih =>
    by_cases hn : P n
    · simp only [Chain.masked,Chain.report,hn,↓reduceIte]
      exact push_turn Meet.Restart.Tagged.Omit.interior
        (fun g₁ => Meet.Restart.Tagged.Omit.kernel ha hi hg e freq m z t g₁) u ih i a
    · simp only [Chain.masked,Chain.report,hn,↓reduceIte,Meet.Restart.Tagged.original hν hS h hψ freq]
      exact hb _ i a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
