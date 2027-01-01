module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar.Bill

/-! The exponent for the strip error and the larger ancestor precision are uniform over all permitted supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar

open Critical Reference Finset Filter Real
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Magnetic.Word.Cross (gap Place)
open scoped Classical Topology

variable {j B m H t N k : ℕ} {u : Site} {C c : ℝ}


variable {f g : ℕ → ℝ}

open Screen (fee price bill)
open Grows (const)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

theorem select (B m k p M : ℕ) (C R S : ℝ) :
    ∃ h n : ℕ, ∀ᶠ j in atTop, Bill B m j k p M h n C R S := by
  let A := fee_bound k (shifted C)
  let E := count_bound B m
  let T := linear S
  have hc := const (by positivity : 0 ≤ (k+1:ℝ)+18+exp 1)
  obtain ⟨d,hd⟩ := (((hc.add A).add E).add T).bound
  obtain ⟨h,hh⟩ := factor_rate M p d k
  have hp := price_bound B m k (shifted C)
  obtain ⟨n,hn⟩ := price_cutoff
    ((const (by norm_num : (0:ℝ) ≤ 16)).mul ((linear R).add hp)) k h
  refine ⟨h,n,?_⟩
  filter_upwards [hd,hh,hn] with j hj hm he
  obtain ⟨β,hβ,hi,hβ',hh',h₂⟩ := hm
  obtain ⟨v,hv,hv'⟩ := he
  have ha := A.nonneg j
  have hg := E.nonneg j
  have ht := T.nonneg j
  have hu := Nat.cast_nonneg (α := ℝ) k
  have hx := exp_pos 1
  exact ⟨d,β,hβ,v,hv,hi,hβ',hh',by linarith only [hj,ha,hg,ht,hx],
    by linarith only [hj,ha,hg,ht,hx,hu],by linarith only [hj,ha,hg,ht,hu],h₂,
    by linarith only [hj,ha,hg,hx,hu],by linarith only [hj,ha,ht,hx,hu],
    by linarith only [hj,hg,ht,hx,hu],hv'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar
end
