module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Grid.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.NormNum

/-! Realize every primary law on a positive integer mesh. The finite
initial change in the radii disappears in both mirror laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter

open Critical Filter MeasureTheory NonGaussian
open Equator.Loop.Time
open Equator.Plane.Bridge (Config)
open Light.Plane (nested_le Hilbert)
open Axis.Purity (frame)
open Planar.Recovery.Plane (Realization)
open Thermal.Dose.Transport.Physical
open Thermal.Exclusion.Delete.Exterior.Shell (Contours)
open Thermal.Exclusion.Detection.Physical.Calibration (Supply)
open Selection.Speed (spacing)
open scoped Topology

variable {ν : ProbabilityMeasure Config} {S : LatticeFamily} {p : RealTest}
    {μ : FieldLaw 2} {U : Ultrafilter ℕ} {R s : ℕ → ℝ} {a d e A b : ℝ}

private theorem Decay.change {X : ℕ → Stress.Fixed.Observable}
    (h : Decay ν U R a d A X) (he : R =ᶠ[U] s) : Decay ν U s a d A X :=
  fun t ht q hq => h t ht q (hq.congr' (he.mono fun n hn => by simp only [hn]))

theorem MirrorLaws.change (h : MirrorLaws ν U R a d e A) (he : R =ᶠ[U] s) :
    MirrorLaws ν U s a d e A := by
  refine ⟨h.radius,h.polar_gap,h.closed_gap,h.bound,?_,?_⟩
  · intro V hv j
    exact (h.polar V ((hv.and he).mono fun n hn => by rw [hn.2]; exact hn.1) j).change he
  intro V w hv hw
  obtain ⟨Z,hZ,hY⟩ := h.primitive V w
    ((hv.and he).mono fun n hn => by rw [hn.2]; exact hn.1) hw
  refine ⟨Z,?_,fun j t ht q hq => ?_⟩
  · filter_upwards [hZ,he] with n hn hs
    rwa [← hs]
  obtain ⟨y,hy,hy'⟩ := (hY j).change he t ht q hq
  exact ⟨y,hy.congr' (he.mono fun n hn => by simp only [hn]),hy'⟩

local notation "Ξ" => Planar.Recovery.Block.Coupling.Space

/-- The two physical estimates on the same realization and on the same
integer mesh. The contour constant may depend on the realization. -/
def Grid.Input (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (p : RealTest) (μ : FieldLaw 2) : Prop :=
  ∀ (t : ℕ → ℝ) (ht : Tendsto t atTop atTop)
    (hl : Tendsto (law ν S (probeUnit ν S p) ∘ spacing ∘ t) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (ρ : Measure Ξ) (_ : IsProbabilityMeasure ρ) (π : ℕ → Ξ → Config) (X : Ξ → Field 2)
    (r : Realization ρ ν.toMeasure μ π X
      fun n => Planar.Recovery.Strong.Mesh.field S (probeUnit ν S p) (spacing (t n)))
    (U : Ultrafilter ℕ) (hu : (U : Filter ℕ) ≤ atTop)
    (W : Ultrafilter (ℕ × ℕ)) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop),
    let ha : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
    let he : ∀ n, ((spacing ∘ t) n).val = (Real.exp (t n))⁻¹ := fun n => Real.exp_neg (t n)
    let H := Hilbert hν (nested_le U hW) (ht.mono_left hu)
    ∀ (d : Mesh.Surface r hν hS ha hl hn hu hW ht he)
      (I : Submodule ℂ H) (hI : IsClosed (I : Set H)) (N : ℕ → ℕ),
      (∀ n, 1 ≤ N n) → Tendsto N U atTop →
      Tendsto (fun i => (N i:ℝ)/Real.exp (t i)) U (𝓝 1) →
      Supply hν hW (ht.mono_left hu) N ∧
      ∃ c ≥ (0:ℝ), ∀ᶠ k in atTop,
        Contours (frame hν hW (ht.mono_left hu) (realizes hν hu hW ht d.heated I hI))
          (motion d.stage d.heated I hI) N c k

theorem Grid.realized (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ primaryLaws ν S p) (hg : Grid.Input hν hS p μ) :
    Realized ν S p μ := by
  intro s hs hlim
  let R n := max 1 (s n)
  have heq : R =ᶠ[atTop] s := (hs.eventually_ge_atTop 1).mono fun _ h => max_eq_right h
  have htop : Tendsto R atTop atTop := hs.congr' heq.symm
  have hR (n) : 1 ≤ R n := le_max_left ..
  let t := Real.log ∘ R
  have ht : Tendsto t atTop atTop := Real.tendsto_log_atTop.comp htop
  have hl : Tendsto (law ν S (probeUnit ν S p) ∘ spacing ∘ t) atTop (𝓝 μ) := by
    refine hlim.congr' ?_
    filter_upwards [heq] with n hn
    simp only [t,Function.comp_apply,hn]
  have hn := (cluster_competes hν hS hp hμ.1).1
  obtain ⟨ρ,hρ,π,X,r,U,hu,W,hW,_⟩ := Axis.MagneticNet.framed hν hS hp μ t ht hl hn
  have ha : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  have he (n) : ((spacing ∘ t) n).val = (Real.exp (t n))⁻¹ := Real.exp_neg (t n)
  obtain ⟨Δ,hd,hc⟩ := hμ.2
  obtain ⟨d⟩ := Mesh.of_primary r hν hS ha hl hn hu hW ht he hp hd hc
  have hcir := Equator.Quiet.Level.Corner.circles hν hS hp hμ.1 Δ hd hc t ht hl hn
    U hu W hW ρ hρ π X r d.kinematics d.disks d.rays
  let H := Hilbert hν (nested_le U hW) (ht.mono_left hu)
  let I : Submodule ℂ H := ⊤
  have hI : IsClosed (I : Set H) := isClosed_univ
  let N n := ⌊R n⌋₊
  have hN (n) : 1 ≤ N n := Nat.le_floor (by simpa using hR n)
  have hratio : Tendsto (fun i => (N i:ℝ)/Real.exp (t i)) U (𝓝 1) := by
    refine (tendsto_nat_floor_div_atTop.comp (htop.mono_left hu)).congr fun i => ?_
    simp only [t,Function.comp_apply,Real.exp_log (zero_lt_one.trans_le (hR i))]
    rfl
  obtain ⟨hp',c,hc',hq⟩ := hg t ht hl hn ρ hρ π X r U hu W hW d I hI N hN
    (tendsto_nat_floor_atTop.comp (htop.mono_left hu)) hratio
  obtain ⟨b,e,q,B,h⟩ := Grid.contour r hν hS ha hl hn hu hW ht he d I hI Current.bounded_twist
    (htop.mono_left hu) hratio hcir hp' hc' hq
  exact ⟨U,hu,b,e,q,B,h.change (heq.filter_mono hu)⟩

theorem filters_of_grid (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) {F : Set (FieldLaw 2)} (hc : IsCompact F) (hF : F ⊆ primaryLaws ν S p)
    (hb : 1 ≤ b) (hg : ∀ μ ∈ F, Grid.Input hν hS p μ) :
    Available ν S p F b :=
  filters_of_mirror hν hS hp Current.bounded_twist hc hb fun μ hm =>
    Grid.realized hν hS hp (hF hm) (hg μ hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter
end
