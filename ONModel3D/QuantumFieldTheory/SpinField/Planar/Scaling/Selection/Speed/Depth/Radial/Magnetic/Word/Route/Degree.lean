module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route.Capacity

/-! A single polynomial exponent bounds the terminal box, the local collars and the full path length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Meet.Reading (project)
open Magnetic.Word.Cluster (Cell)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple)
open Magnetic.Word.Trace (Post Near Path Support advance)
open Magnetic.Word.Track (report Sides)
open Magnetic.Word.Survey (Sensed privateLaw)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m h B j n : ℕ}
    {K : Channel (width m) A} {S T U V : Finset Site} {a : Cell} {i : ℤ}

open Recovery.Layer.Band.Tree (combine)
variable {d k u v : ℕ}

theorem add_degree (hj : 2 ≤ j) (hu : u ≤ j^k) (hv : v ≤ j^k) : u+v ≤ j^(k+1) := by
  rw [pow_succ]
  exact (Nat.add_le_add hu hv).trans ((Nat.mul_two _).symm.le.trans (Nat.mul_le_mul_left _ hj))

def budget (B j d : ℕ) := d * (j^B * (j^3 + j^3))

theorem degree (B : ℕ) (hj : 4 ≤ j) (hw : width m ≤ j) (hd : d ≤ j^2) :
    combine (radius (budget B j d) 0) m ≤ j^(B+11) ∧
      d * (3 + 3 * budget B j d) + 1 ≤ j^(B+11) := by
  have hj₀ : 1 ≤ j := by omega
  have hj₁ : 2 ≤ j := by omega
  let L := budget B j d
  have ht : j^B * (j^3 + j^3) ≤ j^(B+4) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (add_degree hj₁ le_rfl le_rfl)
  have hl : L ≤ j^(B+6) := by
    rw [show B+6 = B+4+2 from rfl,pow_add _ (B+4) 2]
    exact (Nat.mul_comm ..).le.trans (Nat.mul_le_mul ht hd)
  have ha : 4 * L ≤ j^(B+7) := by
    rw [pow_succ _ (B+6),Nat.mul_comm 4]
    exact Nat.mul_le_mul hl hj
  have hb : radius L 0 ≤ j^(B+8) := by
    rw [radius,pow_zero]
    exact add_degree hj₁ (one_le_pow₀ hj₀) ha
  have he : combine (radius L 0) m ≤ j^(B+10) := by
    apply add_degree (k := B+9) hj₁
    · rw [pow_succ _ (B+8)]
      exact Nat.mul_le_mul hb hw
    exact (show m ≤ j by unfold width at hw; omega).trans (le_self_pow₀ hj₀ (by omega))
  have hc : 3 + 3 * L ≤ j^(B+8) :=
    add_degree hj₁ ((show 3 ≤ j by omega).trans (le_self_pow₀ hj₀ (by omega)))
      ((Nat.mul_le_mul_right L (by decide : 3 ≤ 4)).trans ha)
  refine ⟨he.trans (Nat.pow_le_pow_right hj₀ (by omega)),add_degree (k := B+10) hj₁ ?_
    (one_le_pow₀ hj₀)⟩
  rw [pow_add _ (B+8) 2,Nat.mul_comm d]
  exact Nat.mul_le_mul hc hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route
end
