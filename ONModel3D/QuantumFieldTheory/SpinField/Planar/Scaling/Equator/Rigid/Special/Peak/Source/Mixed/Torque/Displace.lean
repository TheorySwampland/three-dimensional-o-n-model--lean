module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Torque.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Torque.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Square
import Mathlib.Tactic.Ring

/-! Move the sampling grid to exactly match the common shift
of the two insertions, before either limit is taken. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Torque

open QFTInfra.Foundation Filter MeasureTheory Critical NonGaussian
open Stress.Fixed
open Stress (Tensor)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Mobius (Table)
open Selection.Network.Mobius.Table (place)
open Selection.Network.Eliminate.Origin.Cap.Traction
open Selection.Network.Eliminate.Origin.Cap.Traction.Remote (Box)
open Source.Flux.Pole (region value)
open Radial.Vertical (tensor)
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Topology ContDiff

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {D : ℝ} {X Y Z : ℕ → Observable} {W : Box u g.a}
    {Λ : Selection.Network.Mobius.Table →ₗ[ℝ] ℝ} {K : Column g} {T U S : Point 2 → Tensor}

open Stress.Fixed.Construction.Displacement (shift_mean)
open QFTInfra.LatticeMaximalCorrelation (shift_shift shift_zero)

private theorem exchange {A B C : Observable} (hν : IsFreeBoundaryState betaChi ν)
    (ha : IsBoundedObservable A) (hb : IsBoundedObservable B) (hc : IsBoundedObservable C) (w : Site) :
    Gap.pairing ν A (shift w B * shift w C) = Gap.pairing ν (shift (-w) A) (B*C) := by
  have he := shift_mean hν ((ha.translate (-w)).mul (hb.mul hc)).1 w
  refine Eq.trans ?_ he
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change A σ * (shift w B σ * shift w C σ) =
    shift w (shift (-w) A) σ * (shift w B σ * shift w C σ)
  rw [shift_shift,add_neg_cancel,shift_zero]

theorem Tracks.displace (ht : Tracks K X W.placed T D) {a : Point 2} {d : ℕ → Site}
    (hd : Tendsto (fun n => Stress.position (g.a n) (d n)) atTop (𝓝 a))
    {x : Point 2} (hx : x-a ∈ band D) (j k : Fin 3) :
    Tendsto (read K (fun n => shift (d n) (X n))
      (slide W (hd.mono_left g.large)).placed g.cell x j k)
      ((𝓝[>] 0).curry (u : Filter ℕ)) (𝓝 (T (x-a) j k)) := by
  have hn : Tendsto (fun n => Stress.position (g.a n) ((-d) n)) atTop (𝓝 (-a)) := by
    refine hd.neg.congr fun n => ?_
    funext l
    simp [Stress.position]
  refine (ht.reads _ hx (g.follows_displaced g.follows_cell hn) j k).congr'
    (eventually_curry_iff.mpr (.of_forall fun e => ?_))
  filter_upwards [ht.bounded,W.bounded] with n hX hW
  let Z := Selection.Network.Eliminate.Origin.Cap.Traction.scaled K.Δ e (K.table j k)
  change Gap.pairing ν (g.read (Grid.displaced g.cell (-a) (-d)) (place (x-a) Z) n)
      (X n * W.placed n) =
    Gap.pairing ν (g.read g.cell (place x Z) n)
      (shift (d n) (X n) * (slide W (hd.mono_left g.large)).placed n)
  rw [slide_placed,sub_eq_add_neg,← place_place,g.displaced_read]
  exact (exchange hν (g.bounded ..) hX hW (d n)).symm

theorem read_sub (K : Column g) {n : ℕ} (hX : IsBoundedObservable (X n))
    (hY : IsBoundedObservable (Y n)) (hZ : IsBoundedObservable (Z n))
    (hW : IsBoundedObservable (W.placed n)) (x : Point 2) (j k : Fin 3) (e h : ℝ) :
    read K (fun n => X n - Y n - h • Z n) W.placed g.cell x j k (e,n) =
      read K X W.placed g.cell x j k (e,n) - read K Y W.placed g.cell x j k (e,n) -
        h * read K Z W.placed g.cell x j k (e,n) := by
  let A := g.read g.cell (place x (Selection.Network.Eliminate.Origin.Cap.Traction.scaled K.Δ e (K.table j k))) n
  have hi {B : Observable} (hb : IsBoundedObservable B) :
      Integrable (fun σ => A σ * (B σ * W.placed n σ)) ν.toMeasure :=
    ((g.bounded ..).mul (hb.mul hW)).integrable _
  have ht : Integrable (fun σ => A σ * (X n σ * W.placed n σ) -
      A σ * (Y n σ * W.placed n σ)) ν.toMeasure := (hi hX).sub (hi hY)
  unfold read Source.Flux.Pole.value Gap.pairing
  change _ = (∫ σ, A σ * (X n σ * W.placed n σ) ∂ν.toMeasure) -
    (∫ σ, A σ * (Y n σ * W.placed n σ) ∂ν.toMeasure) -
      h * (∫ σ, A σ * (Z n σ * W.placed n σ) ∂ν.toMeasure)
  rw [← integral_sub (hi hX) (hi hY),← integral_const_mul,← integral_sub ht ((hi hZ).const_mul _)]
  exact integral_congr_ae (.of_forall fun σ => by
    simp only [A,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
    ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Torque
end
