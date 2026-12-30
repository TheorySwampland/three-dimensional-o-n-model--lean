module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Vacuum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Below twice the magnetic exponent, an arbitrary state is the sum of an odd vector and a multiple of the vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open Filter
open Critical hiding halfTurn
open Stress.Insertion.Radial
open Stress.Shear (emptyWord)
open Stress.Shear.Positive (vacuum)
open Equator.Rigid (normalizedKernel)
open Letter.Packet.Field.Annulus.Symmetry
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped InnerProductSpace

variable {I : Type*} {H : I → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    {l : Filter I} {a : ∀ i, Label → H i} {v : ∀ i, H i} {W : ∀ i, Submodule ℝ (H i)}

variable {Q : FieldLaw 2} {Δ B : ℝ} (s : Spectrum Q Δ)
local notation "K" => normalizedKernel Q

variable {ν : Collision.State}
local notation "J" => action s.system s.orthogonal halfTurn
local notation "V" => vacuum K Δ

def retain (x : space Q Δ) := (1/2:ℝ) • (x-J x + ⟪x+J x,V⟫_ℝ • V)

theorem retain_continuous : Continuous (retain s) := by
  unfold retain
  have h : Continuous J := (J).continuous
  have hu : Continuous fun x : space Q Δ => ⟪x+J x,V⟫_ℝ :=
    (continuous_id.add h).inner continuous_const
  have hv : Continuous fun _ : space Q Δ => V := continuous_const
  exact ((continuous_id.sub h).add (hu.smul hv)).const_smul (1/2:ℝ)

theorem retain_fixed (ha : Physical.Sample ν K) {d : ℝ} (hd : d < 2*Δ)
    {x : space Q Δ} (hx : Eigen (Stress.magneticExtension K) Δ d x) : retain s x = x := by
  have he : Eigen (Stress.magneticExtension K) Δ d (x+J x) := by
    intro t ht
    rw [map_add,← action_flow s.system s.orthogonal ht,hx t ht,map_smul,smul_add]
  have hj : J (J x) = x := by
    change (J * J) x = x
    rw [← map_mul,show halfTurn * halfTurn = 1 from rfl,map_one]
    rfl
  have hh : J (x+J x) = x+J x := by rw [map_add,hj,add_comm]
  have hv := Physical.Vacuum.simple s.system s.orthogonal ha s.positive hd he.band hh
  rw [retain,← hv,show x-J x+(x+J x) = (2:ℝ) • x by rw [two_smul]; abel,smul_smul,
    show (1/2:ℝ)*2 = 1 by ring,one_smul]

include s in
theorem even_removal {γ p : ℝ} (hB : 1 < B) (ha : Physical.Sample ν K)
    (hγ : 1 < γ) (hγ' : γ < p) (hp' : p < 2*Δ) (h : Parity l a v W) :
    Removal (radial K Δ B) (reference Q Δ) ((B⁻¹)^γ)
        (Silent l (fun i => evaluate (a i)) v W) := by
  refine removal_of_band s hB (zero_lt_one.trans (hγ.trans hγ')).le rfl
    (Real.rpow_lt_rpow_of_exponent_gt (inv_pos.mpr (one_pos.trans hB))
      (inv_lt_one_of_one_lt₀ hB) hγ') ?_
  intro d hd x hx
  let b (q : Combination) := ⟪reference Q Δ q + J (reference Q Δ q),V⟫_ℝ
  let f (q : Combination) := (1/2:ℝ) • (q-turn q + Finsupp.single blank (b q))
  refine image_of_focus (reference_dense Q Δ) (retain_continuous s) f ?_
    (fun q => h.silent q (b q)) (retain_fixed s ha (hd.2.trans_lt hp') hx)
  intro q
  unfold f
  rw [map_smul,map_add,map_sub,reference_turn s,reference_blank]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
