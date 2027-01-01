module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Open
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Keep the amplitude, the operator, and the errors between two
charts separate in the scalar product estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Source.Gate (width_pos)
open scoped Topology

variable {s t u h R q r L ℓ C K ε a : ℝ} {x : Point 2} {m : ℕ}

open Equator.Quiet.Profile.Insertion (Frame)
open scoped BoundedContinuousFunction ContDiff

variable {P T : Tile} {B D A E : ℝ} {p : Point 2} {X Y : Tile.Family}
    {F : Frame} {w : Source.Lattice.Window} {W Z : Point 2 → ℝ}

open Leibniz (Bounded)

theorem bounded_diff {f g : Point 2 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hx : ∀ j ≤ (6:ℕ), ∀ V : Fin j → Point 2, (∀ i, ‖V i‖ ≤ 1) →
      |iteratedFDeriv ℝ j f x V - iteratedFDeriv ℝ j g x V| ≤ A) :
    Bounded (f-g) x 6 A := by
  intro j hj V hV
  rw [iteratedFDeriv_sub_apply (contDiff_infty.mp hf j).contDiffAt
    (contDiff_infty.mp hg j).contDiffAt,_root_.sub_apply]
  exact hx j hj V hV

theorem scalar {f g b c : Point 2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c)
    (ha : Bounded f x 6 A) (he : Bounded (f-g) x 6 E)
    (hd : Bounded (b-c) x 6 D) (hk : Bounded c x 6 C)
    (V : Fin 6 → Point 2) (hV : ∀ i, ‖V i‖ ≤ 1) :
    |iteratedFDeriv ℝ 6 (fun y => f y*b y-g y*c y) x V| ≤ 2^6*(A*D+E*C) := by
  have hh : (fun y => f y*b y-g y*c y) = f*(b-c)+(f-g)*c := by
    funext y
    simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply]
    ring
  rw [hh,iteratedFDeriv_add_apply (f := f*(b-c)) (g := (f-g)*c) (contDiff_infty.mp (hf.mul (hb.sub hc)) 6).contDiffAt
    (contDiff_infty.mp ((hf.sub hg).mul hc) 6).contDiffAt,_root_.add_apply,mul_add]
  exact (abs_add_le ..).trans (add_le_add (ha.mul hf (hb.sub hc) hd V hV)
    (he.mul (hf.sub hg) hc hk V hV))

def Price (P : Tile) (F : Frame) (w : Source.Lattice.Window)
    (B : ℝ) (p : Point 2) (C : ℝ) :=
  ∀ i : Fin 3, ∀ x : Point 2, ‖x‖ ≤ 1 →
    ∀ g : Point 2 →ᵇ ℝ, Final.Moment.Test B p g →
      Bounded (read P F w i g) x 6 C

def Difference (P T : Tile) (F : Frame) (w : Source.Lattice.Window)
    (B : ℝ) (p : Point 2) (D : ℝ) :=
  ∀ i : Fin 3, ∀ x : Point 2, ‖x‖ ≤ 1 →
    ∀ g : Point 2 →ᵇ ℝ, Final.Moment.Test B p g →
      Bounded (read P F w i g - read T F w i g) x 6 D

theorem read_smooth (h : P.FixedSmooth F w) (i : Fin 3) (g : Point 2 →ᵇ ℝ) :
    ContDiff ℝ ∞ (read P F w i g) := by
  have hh := h i g (fun _ => 1)
  simp only [Final.Moment.read_one] at hh
  exact hh

theorem fee (r : P.Reader F w ε W X) (h : Plain P F w ε W)
    (hs : P.FixedSmooth F w) (ha : P.AmplitudeBound W A)
    (hc : Price P F w B p C) (i : Fin 3) : Fee B p (X i) (2^6*(A*C)) := by
  intro y hy g hg
  rw [jet_apply (r.smooth i)]
  simp only [plain r h]
  exact ((ha i).2 y hy).mul (ha i).1 (read_smooth hs i g) (hc i y hy g hg)
    (directions 6)
    fun j => (directions_one 6 j).le

theorem fee_difference (r : P.Reader F w ε W X) (r' : T.Reader F w ε Z Y)
    (h : Plain P F w ε W) (h' : Plain T F w ε Z)
    (hs : P.FixedSmooth F w) (hs' : T.FixedSmooth F w)
    (ha : P.AmplitudeBound W A) (hsz : ∀ i, ContDiff ℝ ∞ (T.amplitude Z i))
    (he : ∀ i (x : Point 2), ‖x‖ ≤ 1 → Bounded (P.amplitude W i-T.amplitude Z i) x 6 E)
    (hd : Difference P T F w B p D) (hc : Price T F w B p C)
    (i : Fin 3) : Fee B p (X i-Y i) (2^6*(A*D+E*C)) := by
  intro y hy g hg
  rw [jet_apply (R := X i-Y i) ((r.smooth i).sub (r'.smooth i))]
  simp only [Pi.sub_apply,_root_.sub_apply,plain r h,plain r' h']
  exact scalar (ha i).1 (hsz i) (read_smooth hs i g) (read_smooth hs' i g)
    ((ha i).2 y hy) (he i y hy) (hd i y hy g hg) (hc i y hy g hg)
    (directions 6) fun j => (directions_one 6 j).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
