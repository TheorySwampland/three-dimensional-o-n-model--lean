module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Field.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Pair.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Absorb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single sufficiently large depth controls every mark at every tone.
In particular the root estimate is used inside its proved small-error region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Filter Reference
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Geometry (radius_smul)
open QFTInfra.Foundation (Point radius Config)
open Network.Diagram (radius_triangle radius_distance_comm)
open Seed (Stencil)
open Letter.Period.Magnetic.Short (snap)
open Selection.Return.Local.Smooth (sites)
open Survey (Index)
open scoped Classical Topology

variable {m j n g : ℕ} {x y : Point 2} {D R C ε : ℝ}

open Real

variable {σ L c ρ : ℝ}

structure Range (m g j : ℕ) (σ L C c ρ : ℝ) (a : Signal.Mark) (D : ℝ) : Prop where
  positive : 0 < D
  large : 128 ≤ scale m g a
  low : 4*scale m g a ≤ D
  high : D ≤ C * scale m g a
  precise : accuracy (scale m g a) σ ≤ exp (-c*j)
  small : pairBound C L * accuracy (scale m g a) σ ≤ 1/2
  inverse : ∀ δ ≤ (1:ℝ), C*D^δ ≤ exp (ρ*j)

def ReadyLevel (m g j : ℕ) (σ L C c ρ : ℝ) : Prop :=
  ∀ (d : ℝ) (a : Signal.Mark), (width m:ℝ)^(-(j:ℝ)/3) ≤ d → d ≤ width m →
    a.2.1 = ⌊(width m:ℝ)^j*d⌋₊ →
    Range m g j σ L C c ρ a ((width m:ℝ)^j*d)

theorem ready_level (hw : 1 < (width m:ℝ)) (hg : 0 < g)
    (hσ : 0 < σ) (hC : 1 ≤ C) (hd : 2*denominator m g ≤ C) (L : ℝ) :
    ∃ c > (0:ℝ), ∃ ρ ≥ (0:ℝ), ∀ᶠ j : ℕ in atTop, ReadyLevel m g j σ L C c ρ := by
  let β := (width m:ℝ)
  let p := log β / 3
  have hlog : 0 < log β := log_pos hw
  have hp : 0 < p := div_pos hlog (by norm_num)
  have ht := tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hp)
  have hx := tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨p*σ,mul_pos hp hσ,1+log β,by positivity,?_⟩
  filter_upwards [ht.eventually_ge_atTop (max 128 (2*C)),hx.eventually_ge_atTop (C*β),
    Contact.close_room (mul_pos hp hσ) (2*pairBound C L)] with j ht' hx' hs
  intro d a hl hu hn
  let T := exp (p*j)
  let D := β^j*d
  have hT : 0 < T := exp_pos _
  have ht₀ : 128 ≤ T := (le_max_left _ _).trans ht'
  have ht₁ : 2*C ≤ T := (le_max_right _ _).trans ht'
  obtain ⟨hu₀,hu₁⟩ := interval hw hl hu
  have h₀ : T^2 ≤ D := hu₀
  have hD : 2 ≤ D := by linarith only [h₀,pow_le_pow_left₀ (by norm_num) ht₀ 2]
  obtain ⟨h₁,h₂⟩ := floor_scale (m := m) a hg hn hD
  have h₃ : D ≤ C*scale m g a :=
    h₂.trans (mul_le_mul_of_nonneg_right hd (by unfold scale; positivity))
  have hr : 0 < scale m g a := pos_of_mul_pos_right
    ((by linarith only [hD] : 0 < D).trans_le h₃) (zero_le_one.trans hC)
  have hh := radius_lower hr hT h₀ h₃ ht₁
  have h₄ : accuracy (scale m g a) σ ≤ exp (-(p*σ)*j) := gain hσ hh
  refine ⟨by linarith only [hD],by linarith only [hh,ht₀],h₁,h₃,h₄,?_,?_⟩
  · linarith only [hs,mul_le_mul_of_nonneg_left h₄ (pair_nonneg C L)]
  exact fun δ hd => envelope (by linarith only [hD] : 1 ≤ D) hu₁ (zero_le_one.trans hC) hx' hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
