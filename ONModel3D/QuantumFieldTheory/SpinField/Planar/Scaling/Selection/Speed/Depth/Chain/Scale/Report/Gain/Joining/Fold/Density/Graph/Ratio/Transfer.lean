module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Ratio.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Ratio.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Substitution.Rate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A common price and decay rate suffice for the finite gauge measurements. Compare the two-term program after displacement with the actual coordinates before summing over order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Ratio

open Critical Network Filter Reference PowerSeries WordJet
open Meet (PositiveScale depth window)
open Selection.Path Selection.Path.Series Meet.Resolvent
open Network.Flow (Frame Wide)
open Network.Flow.Mark (Book)
open Real (exp)
open scoped Classical Topology

variable {κ A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {mark : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {o : F.Tables} {u : Wide}
    {R : Selection.Path.Series.Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Selection.Path.Series.Family ℕ X (Table.Map F.Tone)}
    {s k n j m : ℕ} {a : ℤ} {x : X} {l : Filter ℕ} {w : ℕ → ℝ}

open Meet.Trajectory (layer)
open Network.Flow (Fit)
open Finset
variable {B G : ℝ} {J : ℕ → ℝ}

open Reconcile
open Meet.Weight (threshold actual start)
open Lag.Ordinary (argument)
open Magnetic.Word.Geometry (Ready)
open Contact (Words)
open Depth (move)
variable [FiniteDimensional ℝ X] {D η μ ε : ℝ} {b : Book κ} {t : F.Tone}
    {V : ℕ → ℕ → List Signal.Mark → X → Direction} {i : ℤ}

open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {L r : ℕ} {δ α c : ℝ} {T : FormalMultilinearSeries ℝ X X}

variable [Fintype κ] [DecidableEq κ]

def Moving (V : ℕ → ℕ → List Signal.Mark → X → Direction) (b : Book κ) (u : Wide)
    (p : Selection.Path.Series.Family ℕ X (Table.Map F.Tone))
    (s j : ℕ) (t : F.Tone) (k : ℕ) (c : ℝ) : Prop :=
  ∀ T : FormalMultilinearSeries ℝ X X, T 0 = 0 → Rebase.price T k ≤ exp (c*j) →
    ∀ x : X, ‖x‖ ≤ 1 → ∀ q ≤ k,
    |coeff q (Lag.replace T (Short.read b.unit b.base b.left b.right V s j t) x) -
      Layer.load F u.val t * (p s).comp T q (fun _ => x) t| ≤ exp (-c*j)

theorem transfer (hf : Fit F) (hp : ∃ z : ℤ, F.ends.unit.val = F.period^z)
    (o : F.Tables) (m : ℕ) (q : Fin 2) (hF : F.period = width r)
    (hl : (L:ℤ) = (j:ℤ)+i) (hx : ‖x‖ ≤ 1) (hn : k ≤ n)
    (hu : Ready ε (tone hf hp m q) L (atoms _))
    (hc : Substitution.Controls r k 2 mark U V (move i s) L b (tone hf hp m q)
      ε (exp (-1*L)) (exp (-δ*L)))
    (hr : Substitution.Common U s j (move i s) L k (argument R s i))
    (hR : argument R s i 0 = 0)
    (hM : Moving V b u p (move i s) L (tone hf hp m q) k c)
    (hη : 0 < η) (hη' : 4*η ≤ c) (hpr : Rebase.price (argument R s i) k ≤ exp (η*L))
    (hsmall : ∀ y : ℝ, y ≤ exp (η*L) →
      y*(exp (-1*L)+exp (-δ*L)) + exp (-1*L) ≤ exp (-(4*η)*L))
    (hμ : ((k:ℝ)+1)*(2*exp (-(4*η)*L)) ≤ α) :
    testNorm k 1 (Read.word o u R p s n x i (F.gaugePair m q) -
      measured F mark U s j x i m (width r^L) q) ≤ α := by
  have he := raw hf hp m q hF hl hx (by positivity) hu hc hr
  have h₀ := he.trans ((le_add_of_nonneg_right (Real.exp_pos _).le).trans (hsmall _ hpr))
  have h₁ := hM _ hR (hpr.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (show η ≤ c by linarith only [hη,hη']) (Nat.cast_nonneg L)))) x hx
  refine Measure.sum_bound hμ fun d hd => ?_
  rw [Read.coordinate o u R p s n x i (hd.trans hn) (belongs hf hp m q),initial hf,zero_add,
    two_mul]
  have h₂ := (h₁ d hd).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hη')
    (Nat.cast_nonneg L)))
  rw [abs_sub_comm] at h₂
  refine (abs_sub_le _ _ _).trans (add_le_add h₂ ?_)
  refine le_trans ?_ h₀
  rw [← map_sub]
  simpa only [testNorm,realNorm_eq,abs_one,one_pow,mul_one] using
    coeff_le_radius realNorm k 1 hd
      (Lag.replace (argument R s i)
        (Short.read b.unit b.base b.left b.right V (move i s) L (tone hf hp m q)) x -
        measured F mark U s j x i m (width r^L) q)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Ratio
end
