module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Fold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Positive

/-! Clip the tip on each fixed stack. Then the joint transfer can
be applied before averaging over the last folded block. The absolute
comparison uses the very same distribution of real stacks. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection

open Filter
open Cloud (Stage cluster spot)
open Collision.Ring (Stack)
open Collision.Evolution (Fits Budget Band Ensemble)
open Replica.Free (Legs)
open Pole (remote)
open Terminal.Matrix (flow)

variable {ν : State} {z : UnitFn} {Δ : ℝ} {Q : Budget ν z Δ} {S : Stack} {A : Band}
    {X₀ : LatticeFamily} {μ : FieldLaw 2} {b : ℕ → ℝ} {k : ℕ} {s R δ ε T : ℝ}
    {D : Ensemble} {W : Peak.Windows}

theorem combined_fold (p : Bool) (D : Ensemble) (ν : State) (z : UnitFn) (k : ℕ) (R : ℝ)
    (a : Stage) (P N : Legs) :
    combined p D ν z k R a P N = fold (spot (remote R) a) (2*(k+2)) fun l =>
      Cloud.sum D (fun S => block ν z (Coupled.useStack p S) k a P (N++l)) := by
  simp only [combined, Cloud.sum, field_block, fold_sum, fold_const_mul]

private theorem clipped (h : Input ν X₀ z μ Δ) (hb : CollisionLaw μ Δ b)
    (hd : Terminal.Degree b (k+2)) (hs : Proper k s)
    (hD : Evolution.Average D) (hf : ∀ S ∈ D.support, Fits Q A S)
    (p : Bool) (d : ℕ) (hε : 0 < ε) :
    ∀ᶠ a in (cluster : Filter Stage), ∀ {P N : Legs}, Coupled.Clear A a.2 P N →
      P.length+N.length ≤ d →
      |Cloud.sum D (fun S => block ν z (Coupled.useStack p S) k a P N) -
        coefficient k * Coupled.both p D ν z k left (right s) a P N| ≤ ε := by
  filter_upwards [(eventually_all_finset D.support).mpr fun S hS =>
    clip (Coupled.use_fits (hf S hS) p) h hb hd hs d hε] with a ha P N hc hl
  rw [Coupled.both,← Cloud.sum_const_mul]
  exact hD.bound fun S hS => ha S hS hc hl

private theorem rescale {x y z a c u : ℝ} (ha : 0 < a) (hc : 0 < c) (hu : 0 < u)
    (hx : |x - c*y| ≤ ε*u/(2*a)) (hy : |y - z| ≤ ε*u/(2*a*c)) :
    |a / u * x - c / u * (a * z)| ≤ ε := by
  rw [show a / u * x - c / u * (a * z) =
    a/u * (x-c*y) + (a*c/u) * (y-z) from by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul (a*c/u),abs_of_pos (div_pos ha hu),
    abs_of_pos (div_pos (mul_pos ha hc) hu)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx (by positivity))
    (mul_le_mul_of_nonneg_left hy (by positivity))).trans_eq (by field_simp; ring)

theorem pass (h : Input ν X₀ z μ Δ) (hu : UnitCovariance μ Δ)
    (hb : CollisionLaw μ Δ b) (hd : Terminal.Degree b (k+2)) (hs : Proper k s)
    (hr : 10 ≤ R) (ht : 0 ≤ T) (hδ : 0 < δ)
    (hf : Fits Q (band W R hδ) S)
    (hT : Q.M * |T| + Q.M * |T| + S.total Q.M ≤ Q.T) (hε : 0 < ε) :
    ∃ D : Ensemble, Evolution.Average D ∧ (∀ S ∈ D.support, Fits Q (band W R hδ) S) ∧
      ∀ p, ∀ᶠ a in (cluster : Filter Stage),
        Close W a.2 δ ε (actual p D ν z Δ k R s T a)
          (main ν z Δ (Coupled.useStack p S) k R (X s T) (Y s T p) a) := by
  have hx := Evolution.origin_rates h Q.grid hu hb
  have hy := Evolution.tip_rates h Q.grid hu hb hd
  have he := Lower.slope_highest h Q.grid hu hb hd (by omega)
  rw [← hs.2.2] at he
  rw [he] at hx hy
  have hsc := hs.scale_pos T
  have hun := unit_pos Δ (by linarith only [hr] : 0 < R) k
  have hco := coefficient_pos k
  let d := 6+2*(k+2)
  obtain ⟨D,hD⟩ := Coupled.joint hf h hu hb hx hy d left (right s) T hT
    (by positivity : 0 < ε * unit Δ R k / (2 * scale s T * coefficient k))
  refine ⟨D,hD.prob,hD.fit,fun p => ?_⟩
  have ht' : Coupled.time p T = T := by cases p <;> simp [Coupled.time,abs_of_nonneg ht]
  have hclip := clipped h hb hd hs hD.prob hD.fit p d
    (by positivity : 0 < ε * unit Δ R k / (2 * scale s T))
  filter_upwards [probe_clear W hr hδ,hclip,hD.bound p] with a hclear hc hj P N hsites hlen
  rw [actual,main,scaleReading,scaleReading,combined_fold,field,← fold_const_mul,← fold_const_mul]
  refine fold_bound (Cloud.cube_prob ..) fun L hL hsup => ?_
  have hcl := hclear hsites L hsup
  have hl : P.length+(N++L).length ≤ d := by rw [List.length_append,hL]; dsimp [d]; omega
  have hpair := hj hcl hl
  rw [ht'] at hpair
  rw [Coupled.pair,X,Y,Coupled.product_hom]
  exact rescale hsc hco hun (hc hcl hl) hpair

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection
