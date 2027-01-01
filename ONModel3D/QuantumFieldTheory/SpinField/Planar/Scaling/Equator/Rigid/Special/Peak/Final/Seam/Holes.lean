module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Edge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Charge the removed sources by one extra local slope for each common hole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

open WallFilter (m Polar Reading)
open Equator.Quiet.Profile.Insertion (Rate Pricing PositiveSource)
variable {M K H J α ε q l b₁ n : ℝ}

open Price (Paid Packing bundle Hole)
open Single
open Stress.Fixed.Gap
open Stress.Fixed.Construction.WallGate
open Equator.Quiet.Profile.Insertion (CompactSource)
variable {ν : Construction.Mesh.Grid.Law} {i : ℕ} {Z W D U : Finset Site}
    {p₀ p₁ h₀ : Site → ℝ} {C B r : ℝ}

open Source.Expansion (raw)
variable {ι : Type} {b₀ : ι → Hole} {I : Finset ι} {η : ℝ}

open Equator.Quiet.Profile.Insertion (Edge cut_mem cut_zero cut_one)
variable {δ ρ τ σ D₀ : ℝ} {w' : Window}

theorem Load.blank (h : Load f g H R ρ ε)
    (ht : F.t = G.t) (he : Edge J) (hj : 0 ≤ J) (hu : 0 < u) (z : Site) :
    Load (F.blank u z f) (G.blank u z g) H R ρ (ε+H*(J/u*ρ)) := by
  refine ⟨h.first.blank _ _ _,h.second.blank _ _ _,fun x hx => ?_,fun x hx => ?_,?_⟩
  · simp [Frame.blank,Frame.removed,h.left x hx]
  · simp [Frame.blank,Frame.removed,h.right x hx]
  intro x y hx
  have hi := (h.first.range y).1
  have hb := hi.trans (h.first.range y).2
  have hp : F.position z = G.position z := by
    funext n
    change Count.dilation (exp F.t) n z = Count.dilation (exp G.t) n z
    rw [ht]
  have hh := he u hu (x-G.position z) (y-G.position z)
  rw [sub_sub_sub_cancel_right,← dist_eq_norm] at hh
  have ha := cut_mem u (x-G.position z)
  have hm : |1-cut u (x-G.position z)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ha.2)]
    exact sub_le_self _ ha.1
  simp only [Frame.blank,Frame.removed,Pi.sub_apply,hp]
  rw [show g x - g x*cut u (x-G.position z) - (f y-f y*cut u (y-G.position z)) =
    (g x-f y)*(1-cut u (x-G.position z)) -
      f y*(cut u (x-G.position z)-cut u (y-G.position z)) by ring]
  refine (abs_sub ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hm).trans (h.diff _ _ hx)
  rw [abs_mul,abs_of_nonneg hi]
  exact mul_le_mul (h.first.range y).2
    (hh.trans (mul_le_mul_of_nonneg_left hx (by positivity))) (abs_nonneg _) hb

theorem Cells.contact (h : Cells F G K ρ) (hf : Load f g H R (2*ρ) ε)
    (hr : r ∈ Ioc (0:ℝ) 1) (hR : 1 ≤ R) (he : Edge J) (hj : 0 ≤ J)
    (hu : 0 < u) (hv : 640 ≤ u*exp F.t) (hw : ρ ≤ u/8)
    (hb : (9*R)^3*(3*(ε+2*(H*(J/u*(2*ρ))))*K) ≤ r)
    (hk : Price.Rate L) (hp : Pressure.Finite F.ν ⌈exp F.t⌉₊ (H*K+4) 4 C) (hc : 0 ≤ C) :
    Contact F G f g ⌈exp F.t⌉₊ (H*K) C H L r u := by
  have hH := (hf.first.range 0).1.trans (hf.first.range 0).2
  have hρ := (add_pos h.left (exp_pos _)).le.trans h.first
  have hn : 0 ≤ H*(J/u*(2*ρ)) := by positivity
  refine ⟨⟨h.law,h.equal,h.left,h.right,hf.first,hf.second,h.close
    (hf.mono (by linarith only [hn])) hr hR hb,hk,hp,hc⟩,hu,h.clock,hv,
    (le_add_of_nonneg_right (exp_pos _).le).trans (h.first.trans hw),
    (le_add_of_nonneg_right (exp_pos _).le).trans (h.second.trans hw),?_,?_⟩
  · exact fun z => h.close ((hf.blank h.clock he hj hu z).mono
      (by linarith only [hn])) hr hR hb
  intro z
  exact h.close (((hf.blank h.clock he hj hu 0).blank h.clock he hj hu z).mono
    (le_of_eq (by ring))) hr hR hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
