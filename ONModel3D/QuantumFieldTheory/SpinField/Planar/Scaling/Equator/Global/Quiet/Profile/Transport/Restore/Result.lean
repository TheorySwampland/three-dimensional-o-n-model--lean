module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Restore.Volume
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The point counterterm can use its own central hole, independently of the
larger aperture of the scalar at the same site. This pays for restoring the
full differentiated background at the point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (Frame PositiveSource CompactSource cut cut_mem cut_one cut_zero)
open Rigid.Special.Source.Insertion (bulk cov)
open scoped Topology

variable {F : Frame} {a : Velocity} {x y o : Point 2} {i : Fin 3}
    {f ω : Point 2 → ℝ} {B L D u v r M K H : ℝ}

open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.LatticeMaximalCorrelation (shift_sub)
open Selection.Observation.Estimate.Discrete (Raw)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Insertion (point_bounded)

variable {ν : State} {g : Gauge F.ν B} {c : Costs F.ν}
    {U : Raw} {z : Site} {d b e A : ℝ} {X Y : Observable}

open Rigid.Special.Source.Insertion (mean_smul mean_sub mean_add Density)
open Rigid.Special.Source.Lattice (siteAt site_measurable cell_change)
variable {Z : Observable} {ι : Type} {S T : Point 2 → Observable}

open Selection.Speed (spacing)
open Construction.Displacement (step)
open QFTInfra.LatticeMaximalCorrelation renaming shift → translateMark

variable {I : Finset Site} {j : Fin 3} {w : Site} {χ : Site → ℝ}

open Insertion (cut_scale cut_smooth cut_compact Edge)
variable {p q v₀ : Point 2} {C J : ℝ}

open Insertion (Pricing Rate expense)
open Equator.Quiet.Profile.Price (Exponential Hole)
variable {P : Pricing F.ν B} {q₀ : Hole} {G : Point 2 → ℝ}

open Rigid.Special.Final.Single (Points)
open QFTInfra.LatticeMaximalCorrelation (shift_zero)
variable {n : ℕ} {N R : ℝ}

def gapDensity (F : Frame) (u : ℝ) (i : Fin 3) (f ω : Point 2 → ℝ) (x : Point 2) :=
  variation F (special i) f ω x * probePair F f x -
    variation F (special i) (F.blank u 0 f) ω x * firstPair F u f x

def pointVariation (F : Frame) (u : ℝ) (i : Fin 3) (f ω : Point 2 → ℝ) :=
  read F f (F.point 0) (F.field (variation F (special i) f ω)) -
    read F f (F.mask u 0 f (F.point 0)) (F.field (variation F (special i) (F.blank u 0 f) ω))

theorem gap_integral (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hf : Regular B D M f ω) (hk : Edge K) (hK : 0 < K) (hu : 0 < u) (i : Fin 3) :
    Integrable (gapDensity F u i f ω) ∧
    pointVariation F u i f ω = ∫ x, gapDensity F u i f ω x := by
  obtain ⟨_,hg⟩ := hf.blank F hk hK hu
  have hw := Frame.covered_weight hρ hf.source.toCompactSource
  have hp := point_bounded (F := F) hρ 0
  have hx := mask_bounded hρ hf.source.toCompactSource u hp
  have ha := Density.average hρ (hf.variation_compact hν (special i)).integrable hw hp
  have hb := Density.average hρ (hg.variation_compact hν (special i)).integrable hw hx
  have he : gapDensity F u i f ω = fun x =>
      variation F (special i) f ω x * F.mean f (F.point x * F.point 0) -
      variation F (special i) (F.blank u 0 f) ω x * F.mean f (F.point x * F.mask u 0 f (F.point 0)) := by
    funext x
    rw [gapDensity,probePair,firstPair,mul_comm (F.point 0),mul_comm (F.mask u 0 f (F.point 0))]
  rw [he]
  refine ⟨ha.integrable.sub' hb.integrable,?_⟩
  rw [integral_sub ha.integrable hb.integrable,← ha.value,← hb.value]
  rfl

def pointCost (g : Gauge ν B) (u D H K N : ℝ) :=
  2*(neighbourhood B D H K*u)*Points.pairCost g.price g.C N * nearMass +
    variationCost B D H D * pointGap g N u * (2*D)^3

theorem point_restore (h : Fine F g u) (hf : Regular B D M f ω)
    (hs : Shield.Separation N n) (hn : (n:ℝ) ≤ F.ρ*exp F.t)
    (hd : 1 ≤ D) (hu : 10^8*u ≤ 1) (ht : Slope F.ν H) (hk : Edge K) (hK : 0 < K)
    (i : Fin 3) :
    |pointVariation F u i f ω| ≤ pointCost g u D H K N := by
  have hv := h.ready.positive.trans_le h.space
  have hD := zero_lt_one.trans_le hd
  have hB := (hf.range 0).1.trans (hf.range 0).2
  have hH := ht.positive
  have hN := hs.pos
  have hp := Points.pair_pos g.price (points h).positive hN.le
  have hc := g.positive
  have hb : 0 ≤ neighbourhood B D H K := by unfold neighbourhood variationCost; positivity
  obtain ⟨hi,he⟩ := gap_integral g.price.free h.smooth hf hk hK hv i
  rw [he,pointCost]
  refine local_integral hi hd hu (by positivity) (by unfold variationCost pointGap; positivity)
    (fun x hx he => ?_) (fun x he hx => ?_) (fun x hx => ?_)
  · obtain ⟨h₁,h₂⟩ := near_pair h hf.source hs hn hx
    obtain ⟨ha,hb'⟩ := variation_near hf hD.le ht hk hK
      ⟨hv,by linarith only [hv,hu]⟩ he i
    rw [gapDensity]
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul ha h₁ (abs_nonneg _) (by positivity))
      (mul_le_mul hb' h₂ (abs_nonneg _) (by positivity))).trans_eq (by ring)
  · have hh : 4*u < ‖x‖ := by linarith only [hv,he]
    rw [gapDensity,variation_same hf F i hv hh,← mul_sub,abs_mul]
    exact mul_le_mul (variation_le hf hD.le ht hD hx i)
      (far_pair h hf.source hs hn he.le) (abs_nonneg _) (by unfold variationCost; positivity)
  have hh : 4*u < ‖x‖ := by linarith only [hv,hu,hx,hd]
  rw [gapDensity,variation_same hf F i hv hh,variation_far hf F i hx,zero_mul,zero_mul,sub_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
