module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamp.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamp.Opening
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The working radius tends to infinity independently of the chosen
unit. Once the scalar thresholds are met, the original visit supplies
all costs needed by the aperture comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_smooth cut_compact CompactSource PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open Source.Insertion (drive driveTest)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control}
    {F : Frame} {w : Window} {A B C D K R L m a q p l M H ρ : ℝ}
    {Y : Shell F.ν A G} {ω f g : Point 2 → ℝ} {c x y z : Point 2}

open Moment.Chart (plain amplitude tail amplitude_pos amplitude_le tail_mem)
open Moment.Trial (SourceData Length Budget)
open Source.Expansion (affine)

open Source.Tail (Mixture Patch)
open Offset (widen)
variable {J : Site → ℝ} {v : ℝ} {i : Fin 3}

variable {T e ε P d κ : ℝ} {n : ℕ} {r : Rates}

variable {μ σ Λ C₀ δ : ℝ}

open Selection.Speed (spacing)
open Stress.Fixed.Construction.Response (mesh mesh_val)
variable {S : LatticeFamily} {p₀ : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p₀ ≠ 0}
    {s : Scene hν hS hp} {O : Set (FieldLaw 2)} {j : Peak.Sample}

variable {Y₀ : Shell ν A G} {N : ℝ}

structure Stage (Y : Shell ν A G) (r : Rates) (K C T N M : ℝ) : Prop where
  start : N ≤ M/2
  domain : 5 ≤ margin r M
  base : Budget Y C (Chart.price K) (reach r M)
  time : 4 ≤ exp (M/2)
  mesh : (Y.P.n:ℝ) ≤ exp (M/2)
  mass : Y.P.C^2 ≤ reach r M
  dose : Chart.cost K*plain K ≤ reach r M
  loss : 4*T ≤ reach r M
  center : hole r M ≤ 1/4

theorem stages (h : Fine r G μ e σ Λ) (Y : Shell ν A G) (K C T N : ℝ) :
    ∀ᶠ M in atTop, Stage Y r K C T N M := by
  have hm : Tendsto (fun x : ℝ => x/2) atTop atTop := tendsto_id.atTop_div_const two_pos
  have he := tendsto_exp_atTop.comp hm
  have ht := tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (mul_pos two_pos h.lower))
  filter_upwards [hm.eventually_ge_atTop N,h.margin_tends.eventually_ge_atTop 5,
    h.tends.eventually (Trial.available Y C (Chart.price K)),he.eventually_ge_atTop 4,
    he.eventually_ge_atTop (Y.P.n:ℝ),h.tends.eventually_ge_atTop (Y.P.C^2),
    h.tends.eventually_ge_atTop (Chart.cost K*plain K),h.tends.eventually_ge_atTop (4*T),
    ht.eventually_le_const (by norm_num : (0:ℝ) < 1/4)]
    with M h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩

theorem opening (h : Stage Y r K C T N M) (hr : Fine r G Y.μ e Y.σ Λ)
    (hp : p ≤ 1) (hD : Offset.Delta Y T) (hT : 1 ≤ T)
    (hk : Optics.Constants F.ν K) (hA : plain K+1 ≤ A) (hB : 13568 ≤ A)
    (hf : F.ρ = hole r M)
    (hw : Packet F Y (band r M) (M/2) a q p C (band r M).v)
    (hd : Drift F (M/2) a p C) :
    Opening F (band r M) Y r M a q p C K e Λ T := by
  have ht := exp_le_exp.mpr hw.time
  have hb := (hw.primitive.at_one G.rate.le hw.depth).1.bounded
  have hz := hr.stages (hr.sufficient h.domain)
  have h₁ : (reach r M)⁻¹ ≤ (band r M).a :=
    (hr.wide h.domain).2
  refine ⟨⟨hw,hk,hb,hA,hB,(hr.wide h.domain).1,h₁,h.base,hf.le.trans h.center,
      h.time.trans ht,h.mesh.trans ht,h.mass,h.dose⟩,
    ⟨h.domain,?_,hz.2.1,hz.2.2.1,h.base.constant,hp,hd⟩,hr,hT,h.loss,hD,rfl,rfl⟩
  linarith only [hz.2.1,h.domain]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp
end
