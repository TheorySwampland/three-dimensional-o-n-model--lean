module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Retained
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Delivery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Micro
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Canonical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Denominator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Radius
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The collar at the inversion sphere may already have a variable
number of retained sites. Group all first insertions with the same
two sets of sites before the first ordinary layer. Only the extra sites
need an exponential weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open Real (exp)
open Spherical.Pressure (Tower)
variable {V : ℕ → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {N K n : ℕ} {r C L u B H X : ℝ} {c : ℕ → ℝ}

def Seam (c : ℕ → ℝ) (K N : ℕ) (u H : ℝ) (n : ℕ) (X : ℝ) : Prop :=
  ∃ (I : Type) (s : Finset I) (d : I → ℕ) (p : I → ℝ) (y : I → ℂ) (B : ℝ),
    0 ≤ B ∧ (∀ i ∈ s, 0 ≤ p i) ∧ (∑ i ∈ s, B*p i*exp (d i)) ≤ H ∧
    (∀ i ∈ s, Retained c K N u B 0 (n+d i) (p i) (y i)) ∧ (X:ℂ) = ∑ i ∈ s, y i

theorem Seam.single (hH : 0 ≤ H) (h : Retained c K N u H 0 n 1 (X:ℂ)) :
    Seam c K N u H n X := by
  refine ⟨Unit,{()},fun _ => 0,fun _ => 1,fun _ => X,H,hH,fun _ _ => zero_le_one,
    by simp,fun _ _ => h,by simp⟩

theorem Seam.bound (w : Tower V N r C L) (x : ∀ i, V i)
    (hx : ∀ i < N, x (i+1) = w.T i (x i)) (hs : ∀ i ≤ N, ‖x i‖ ≤ r+r)
    (h : Seam (scalar w x) K N u H n X) (hu : 0 ≤ u) (hk : 8*K*u ≤ 1) :
    X ≤ H*exp n*w.Z 0 (x 0)^2 := by
  obtain ⟨I,s,d,p,y,B,hB,hp,ht,hy,he⟩ := h
  have hn : normalization (scalar w x) 0 N = w.Z 0 (x 0)^2 := by
    rw [w.product x hx hs,normalization,← range_eq_Ico,prod_pow]
    rfl
  have ha (i) (hi : i ∈ s) : ‖y i‖ ≤ B*p i*exp (d i)*exp n*w.Z 0 (x 0)^2 := by
    have hi' := hp i hi
    have hb := ((hy i hi).debit hu hk).bound hB
    rw [hn] at hb
    refine hb.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_of_le_one_left (Nat.cast_nonneg _) (allowance_le hu hk _ _)))
      (by positivity)).trans_eq ?_)
    rw [Nat.cast_add,Real.exp_add]
    ring
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs,← Complex.norm_real,he]
  refine (norm_sum_le ..).trans ((sum_le_sum ha).trans ?_)
  rw [← sum_mul,← sum_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le)
    (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end

/-! The two-sheet retained pressure computation attaches to the
same positive partition and microscopic initial condition as the
one-sheet polynomial. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset MeasureTheory StatisticalMechanics Filter Critical
open Planar.Recovery
open Planar.Recovery.Cell (Row atom)
open scoped Classical Topology ENNReal
local notation "Ω" => SpinConfiguration 2

open Spherical.Pressure (Tower Schedule Prefix Micro Tuned)
open Real (exp)
open Reference

structure Pairing (Z X C : ℝ) (R : ℕ) where
  H : ℝ
  u : ℝ
  K : ℕ
  n : ℕ
  depth : ℕ
  radius : ℝ
  budget : ℝ
  slope : ℝ
  V : ℕ → Type
  [group : ∀ i, NormedAddCommGroup (V i)]
  [space : ∀ i, NormedSpace ℝ (V i)]
  orbit : Tower V depth radius budget slope
  point : ∀ i, V i
  upper : 0 < H
  tiny : 0 ≤ u
  capacity : 8*K*u ≤ 1
  initial : (n:ℝ) ≤ C*Energy.volume R
  terminal : H ≤ exp (C*Energy.volume R)
  follow : ∀ i < depth, point (i+1) = orbit.T i (point i)
  interior : ∀ i ≤ depth, ‖point i‖ ≤ radius+radius
  partition : orbit.Z 0 (point 0) = Z
  paired : Seam (scalar orbit point) K depth u H n X

attribute [instance] Pairing.group Pairing.space

variable {V : ℕ → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {I : Type} [Fintype I]
    {a : Schedule} {P : Prefix a} {m n N R K : ℕ} {X H u C Z : ℝ}
    {w : Tower V N a.r P.C a.L} {B : ∀ i, V i} {b : F}
    {G : Observation.Grid m I} {Q : FieldLaw 2} {f : Micro F w G Q}

def Pairing.of_tuned (h : Tuned f b B) (hz : G.polynomial Q (f.read b) = Z)
    (hH : 0 < H) (hu : 0 ≤ u) (hk : 8*K*u ≤ 1)
    (hn : (n:ℝ) ≤ C*Energy.volume R) (hb : H ≤ exp (C*Energy.volume R))
    (hX : Seam (scalar w B) K N u H n X) : Pairing Z X C R where
  H := H
  u := u
  K := K
  n := n
  depth := N
  radius := a.r
  budget := P.C
  slope := a.L
  V := V
  orbit := w
  point := B
  upper := hH
  tiny := hu
  capacity := hk
  initial := hn
  terminal := hb
  follow := h.layer
  interior i hi := (h.bound i hi).1.trans (le_add_of_nonneg_right P.radius.le)
  partition := by rw [← h.initial,f.polynomial _ (h.size.trans
    (le_add_of_nonneg_right P.radius.le)),hz]
  paired := hX

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end

/-! The pressure argument can choose its own representation of
the magnetic exterior. The deleted box and the common expectation
are fixed independently of any discrete approximation. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset MeasureTheory StatisticalMechanics Filter Critical
open Planar.Recovery
open Planar.Recovery.Cell (Row atom)
open scoped Classical Topology ENNReal
local notation "Ω" => SpinConfiguration 2

open NonGaussian
open Equator.Rigid (axialUnit normalizedLaw)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter.Restart (wide)
open Joining.Experiment.Reading (shrink reciprocalWidth)
open Selection.Letter.Packet.Field.Annulus (move_preserving measurable_move)
variable {S : LatticeFamily} {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ : ℝ}
    {z : Spacing → Spacing} {m R L : ℕ} {v : Site}

open Planar.Recovery (Cut)
open Recovery.Plane (Realization)
open Recovery.Separation.Transfer (Vanishes)
open QFTInfra.Foundation (Point)
variable {X : Type} [MeasurableSpace X] {ρ : ProbabilityMeasure X}
    {F : ℕ → Ω → Field 2} {G : X → Field 2} {π : ℕ → X → Ω}
    {U : Set (Point 2)} {u : ℕ → Cut} {j : ℕ} {q : Row j}

open UniqueCFT.Report (Law)
open Joining.Experiment (Sample)
open Joining.Experiment.Reading (Follow weighted exterior_test exact_outer)
open Recovery.Letter (Word)
variable {A : Type} [Fintype A] [Nonempty A]
    {H : Word A m → Law A} {a : ℕ → Sample A m}
    {B : Reference.Sensor (Field 2) (Word A m)}
    {hν : IsFreeBoundaryState betaChi ν} {j₀ : ℕ → ℕ}
    {Z : Finset Site} {r : ℕ}
    {w : ↥Z → Word A m → ℝ}

open Joining.Experiment (Pixels Profile)
open Translation (Tilt)
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {τ δ H₀ κ η : ℝ} {n : ℕ} {T : ℕ → Tilt (Word A m)}
    {s : ℕ → ℕ} {D : ℕ × ℕ → ℕ}
    {r₀ : Carrier.Tier.Route A (Word A m)}
    (p : ℕ × ℕ → Pixels A) (σ₀ : Ω) (h : ∀ n, (T n).Disk δ H₀) (ht : |τ| < δ)
    (K : ℕ × ℕ → ℕ → Site → Word A m → Law A)
    (y : ∀ i, Profile ν r₀ κ η (D i))


open Carrier Reference
open Reflect.Readout (expect)
variable {V : Type} [Fintype V] [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {J : Word A m → Law V} {b : V → A} {G₀ : Balance.Book (Word A m) V}
    (t : Balance.Track A r₀ J b G₀)

open Translation.Placement (install Outer margin)
open Recovery.Layer.Match
open Inversion (cap)
variable {W : Reader (Word A m)} {C : ℝ} {η₀ : RealTest} {c : Spacing}
    {K₀ : ℕ}

def Reflected (Q : FieldLaw 2) (Δ : ℝ) (T : Tilt (Word A m)) (τ : ℝ)
    (B : Reference.Sensor (Field 2) (Word A m)) (s K₀ : ℕ) (v : Site) (R : ℕ) (C : ℝ) :=
  ∃ hv : ∀ i ∈ box (Square.erase K₀ (m+R+1)), v+i ∈ T.zone ∪ box s,
    ∃ g : (Probe → ℝ) → ℝ, Measurable g ∧
      (∀ ω, weighted B (fun z => fun b => (1+T.u z.val b τ).re)
        (position hv) 1 (shrink Δ m ω) =
        g (Reflection.read (reflectedAt Δ) (center Δ m (Square.size (m+R+1)) v ω))) ∧
      Nonempty (Pairing (T.partition τ).re (common g (normalizedLaw Q) Δ) C R)

include h ht in
theorem partition_pos : 0 < ((T n).partition τ).re := by
  have hp := (h n).positive ht
  have he : (T n).partition τ =
      (Reflect.Readout.expect (T n).base (Translation.weight (T n) τ) : ℂ) := by
    simp only [Translation.Tilt.partition,Translation.scan,hp.real,
      integral_complex_ofReal,Reflect.Readout.expect]
  rw [he,Complex.ofReal_re]
  exact hp.partition _

theorem removable (hk : 2 ≤ K₀) (d : ℕ) :
    2 * width (Square.size d) + 1 ≤ Square.erase K₀ d := by
  have ht := Nat.mul_le_mul_right (width (Square.size d)) hk
  have hu := width_pos (Square.size d)
  rw [Square.erase,add_mul,one_mul]
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
