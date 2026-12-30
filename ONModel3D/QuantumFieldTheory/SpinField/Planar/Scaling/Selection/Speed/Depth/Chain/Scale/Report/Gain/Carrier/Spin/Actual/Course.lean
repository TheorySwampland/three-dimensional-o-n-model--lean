module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Class
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Joint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.History
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The actual chain of tagged reports is a course for symmetric inputs.
The wall of one level is the width of the cell of the level before, and
the elimination ratio is the number of cells per half side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory Stress
open Critical Stress.Fixed Stress.Fixed.Construction Meet Reference
open NonGaussian (betaChi)
open Recovery.Layer.Band.Tree (one combine)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet.Restart
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open Equator.Window.Prediction (gap)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "θ" => StatisticalMechanics.shift (N := 2)

/-- The radius of the wall and the step of the grid at one level. -/
def mesh (m L a l : ℕ) : ℕ := width (Chain.radius m L (a+l))

theorem mesh_steps {m : ℕ} (hm : 1 ≤ m) (L a : ℕ) :
    Steps m (17*width m) (mesh m L a) (mesh m L a) (fun l => m*mesh m L a l) := by
  have hs (l : ℕ) : mesh m L a (l+1) = width m*mesh m L a l := by
    change width (combine m (Chain.radius m L (a+l))) = _
    rw [Recovery.Layer.Band.Tree.width_combine,Nat.mul_comm]
    rfl
  have hp (l : ℕ) : 1 ≤ mesh m L a l := width_pos _
  refine ⟨hs,hp,fun l => Nat.le_mul_of_pos_left _ hm,fun l => ?_,fun l => ?_⟩
  · have h₁ : 17 ≤ 17*width m := Nat.le_mul_of_pos_right _ (width_pos m)
    have h₂ := Nat.mul_le_mul_left (mesh m L a l) h₁
    have := hp l
    omega
  · rw [hs]
    have h₁ : width m*mesh m L a l = m*mesh m L a l+m*mesh m L a l+mesh m L a l := by
      unfold width
      ring
    rw [h₁,Nat.mul_comm (mesh m L a l)]
    omega

theorem mesh_inside {m : ℕ} (hm : 1 ≤ m) (L a l : ℕ) : mesh m L a l ≤ Chain.radius m L (a+l+1) := by
  change _ ≤ m*width (Chain.radius m L (a+l))+Chain.radius m L (a+l)
  exact (Nat.le_mul_of_pos_left _ hm).trans (Nat.le_add_right _ _)

theorem mesh_cells {m : ℕ} (hm : 1 ≤ m) (L a : ℕ) :
    Cells m (fun l => Chain.radius m L (a+l+1)) (mesh m L a) (mesh m L a) :=
  ⟨fun _ => rfl,fun _ => rfl,fun l => (width_pos _).trans_le (mesh_inside hm L a l),
    mesh_inside hm L a⟩

theorem size_tangent {A : Type} [Fintype A] {ℓ : ℕ} {V : Ω → A → ℝ}
    (hV : ∀ a, IsBoundedObservable fun σ => V σ a) :
    size 1 (reach ℓ) (total V) = Gain.size ℓ V := by
  rw [size_one (total_bounded hV)]
  exact integral_congr_ae (.of_forall fun σ => abs_of_nonneg (total_nonneg V σ))

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {A J E : Type} [Fintype A] [Fintype J]
    [MeasurableSpace A] [NormedAddCommGroup E] {q r m L a n : ℕ} {ψ : RealTest}
    {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ freq z t : ℝ} {g : J → RealTest} {hν : IsFreeBoundaryState betaChi ν}
    {hS : IsRawField S} {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}

theorem course (hm : 1 ≤ m) {s : ℕ} (hs : 2 ≤ s) (hsm : s ≤ m)
    (hmargin : ∀ b i, Mask.coefficient m (Tag.menu ψ f) g b i ≠ 0 → gap 0 i+s ≤ m)
    (hacc : ∀ l ≤ n, Chain.accepted ν g m z t L (a+l))
    (hadm : ∀ l ≤ n, Chain.Admissible ν ψ e freq δ
      (Chain.masked hν hS h hψ (Chain.accepted ν g m z t L) freq g m z t L (a+l+1)))
    (hacc' : ∀ l < n, Chain.accepted ν g m z t L (a+l+1))
    (hshrink : Chain.Gain.Shrinks ν ψ f R e freq δ g m z t (1/2))
    {c : Law (A × Tag.Bits)} (hflat : ∀ x b b', c.mass (x,b) = c.mass (x,b'))
    {C η : ℝ} {low : ℕ → E → Ω → ℝ} {coef : ℕ → (Ω → ℝ) → E}
    (hlow : ∀ l < n, ∀ x, low l x ∈ Even ν)
    (hrem : ∀ l < n, Removal (Even ν) (mesh m L a l) (m*mesh m L a l) C η (low l) (coef l)) :
    Course ν (Tagged.Omit.channel ψ f R e freq g m z t) c (17*width m)
      (fun l => Chain.radius m L (a+l+1)) (mesh m L a) (mesh m L a) (fun l => m*mesh m L a l)
      (fun l => mesh m L a l*s) (fun l => reader (Chain.masked hν hS h hψ
        (Chain.accepted ν g m z t L) freq g m z t L (a+l+1)))
      C η low coef (Even ν) (fun l => {V | Gain.Tangent (Chain.radius m L (a+l+1)) V}) n := by
  let P (i : ℕ) := Chain.masked hν hS h hψ (Chain.accepted ν g m z t L) freq g m z t L i
  let K := Tagged.Omit.channel ψ f R e freq g m z t
  have hK : Mixing.Interior K := Tagged.Omit.interior
  have hrule : Terminal.rule hK = Mask.update ψ f R e freq g m z t := Tagged.Omit.rule
  have hstep (i : ℕ) (hi : Chain.accepted ν g m z t L i) :
      P (i+1) = (one (P i) m (Terminal.rule hK)).output := ite_eq_left hi
  have hcont (i : ℕ) := Gain.masked_continuous hν hS h hψ (Chain.accepted ν g m z t L) freq g m z t L i
  have hsteps := mesh_steps hm L a
  have hcells := mesh_cells hm L a
  have hzero {l : ℕ} {V : Ω → A × Tag.Bits → ℝ} (hV : Gain.Tangent l V) := hV.zero
  have hout {l : ℕ} {V : Ω → A × Tag.Bits → ℝ} (hV : Gain.Tangent (Chain.radius m L (a+l+1)) V) :
      outward (reader (P (a+l+1))) K (fun e => θ (width (Chain.radius m L (a+l+1)) • e)) V =
        Gain.Private.output m (Mask.update ψ f R e freq g m z t) (P (a+l+1)) V := by
    rw [outward_eq hK _ hV.zero,hrule]
  have houtc {l : ℕ} {V : Ω → A × Tag.Bits → ℝ} (hV : Gain.Tangent (Chain.radius m L (a+l+1)) V)
      (b : A × Tag.Bits) : Continuous fun σ => outward (reader (P (a+l+1))) K
        (fun e => θ (width (Chain.radius m L (a+l+1)) • e)) V σ b := by
    rw [hout hV]
    exact Gain.Private.output_continuous _ (hcont _) hV.continuous b
  refine ⟨hsteps,hcells,hK,fun l hl => ?_,fun l _ e σ i => ?_,fun l hl => ?_,fun l => ⟨?_,?_⟩,hrem,
    fun l _ => ⟨fun V hV b => .of_continuous (hV.continuous b),fun V hV => hV.support,
      fun V hV => hV.zero⟩,fun l _ V hV b => .of_continuous (houtc hV b),fun l hl V hV => ?_,
    fun l hl X hX _ => descend_even hν (hlow l hl _) hX _ _ _,fun l hl X hX hXs V hV => ?_⟩
  · change Coarse (reader (P (a+l+1))) K (reader (P (a+l+1+1)))
    rw [hstep _ (hacc' l hl)]
    exact coarse_one hK _
  · have hr := Chain.masked_repeated hν hS h hψ (Chain.accepted ν g m z t L) freq g m z t L (a+l+1)
    change (P (a+l+1)).read _ i = (P (a+l+1)).read σ (e+i)
    rw [hr _ i,hr σ (e+i),shift_shift]
    refine congrArg (fun v => (P (a+l+1)).read (θ v σ) 0) ?_
    simp only [Stress.Fixed.Construction.Mesh.Root.Block.center,zero_add,smul_add]
  · change Inner (reader (P (a+l+1))) (combine m (Chain.radius m L (a+l)))
      (width (Chain.radius m L (a+l))*s)
    rw [hstep _ (hacc l hl),hrule]
    exact inner_one hsm (central_mask hmargin) _
  · rw [Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ hs
  · change _ ≤ m*width (Chain.radius m L (a+l))+Chain.radius m L (a+l)
    rw [Nat.mul_comm m]
    exact (Nat.mul_le_mul_left _ hsm).trans (Nat.le_add_right _ _)
  · have h₁ := hshrink (hacc' l hl) (hadm l hl.le) (hcont _) hV.velocity
    have h₂ : ∀ b, IsBoundedObservable fun σ => fromWall (Chain.radius m L (a+(l+1)+1))
        (fun τ => outward (reader (P (a+l+1))) K
          (fun e => θ (width (Chain.radius m L (a+l+1)) • e)) V τ b) σ := fun b =>
      (IsBoundedObservable.of_continuous (houtc hV b)).gibbsAverage _
    refine (size_tangent h₂).trans_le ?_
    rw [size_tangent fun b => .of_continuous (hV.continuous b)]
    rw [show (fun σ b => fromWall (Chain.radius m L (a+(l+1)+1)) (fun τ => outward (reader (P (a+l+1)))
      K (fun e => θ (width (Chain.radius m L (a+l+1)) • e)) V τ b) σ) = Gain.Private.wall
        (combine m (Chain.radius m L (a+l+1))) (Gain.Private.output m (Mask.update ψ f R e freq g m z t)
          (P (a+l+1)) V) from by rw [hout hV]; rfl]
    exact h₁
  · have hr := hrem l hl
    have hY := Even.sub hX (hlow l hl (coef l X))
    have hYs : DependsOn (fun σ => X σ-low l (coef l X) σ) (box (m*mesh m L a l) : Set Site) :=
      fun σ τ e => congrArg₂ (· - ·) (hXs.mono (Finset.coe_subset.mpr
        (Cut.box_subset (hsteps.larger l))) e) (hr.support _ e)
    have h₁ : Gain.Tangent (combine m (Chain.radius m L (a+l+1))) (Gain.advance m
        (Mask.update ψ f R e freq g m z t) (P (a+l+1)) V) :=
      hV.advance (hcells.positive l) (hadm l hl.le).1 (hcont _) ψ f R e freq g m z t
    have h₂ := spread_tangent hν (hadm (l+1) hl).1 (hcont _) hflat (hsteps.positive (l+1))
      (hcells.wall (l+1)) (Even.gather hν hY (mesh m L a l) m) (gather_support hYs (hsteps.inside l))
      (grid (width (Chain.radius m L (a+l+1))) m)
    have h₃ := tangent_add h₁ h₂
    have he : (nextChange (reader (P (a+l+1))) (reader (P (a+(l+1)+1))) K c (Chain.radius m L (a+l+1))
        (Chain.radius m L (a+(l+1)+1)) (mesh m L a (l+1)) (mesh m L a l)
        (fun σ => X σ-low l (coef l X) σ) V) = fun σ b => Gain.advance m
          (Mask.update ψ f R e freq g m z t) (P (a+l+1)) V σ b+spreadChange (reader (P (a+(l+1)+1))) c
            (Chain.radius m L (a+(l+1)+1)) (mesh m L a (l+1)) (grid (width (Chain.radius m L (a+l+1))) m)
            (gather (mesh m L a l) m fun σ => X σ-low l (coef l X) σ) σ b := by
      funext σ b
      unfold nextChange
      rw [hout hV]
      rfl
    change Gain.Tangent _ _
    rw [he]
    exact h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
