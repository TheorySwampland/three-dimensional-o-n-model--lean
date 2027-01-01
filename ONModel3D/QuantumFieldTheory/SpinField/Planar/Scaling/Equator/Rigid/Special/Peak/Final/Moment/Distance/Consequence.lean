module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Combined
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! One price controls the complete distant reading and every sufficiently remote tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource dyadicCost)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile (Primitive)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (coefficient)
open Asymmetric (Decay vacuum)

namespace Distance

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ}
    {S : Shell F.ν B g} {W : Window} {c : Point 2}
    {A D R X L t p ε δ β : ℝ} {J : Site → ℝ} {i : Fin 3}


variable {ν : Construction.Mesh.Grid.Law} {η U j N T C₀ K₀ : ℝ}

variable (m : Driver F S W M a q p D l b U η T K L j K₀ C₀)
    (y : Field F W ω c a H β)

include m y


theorem bound (hf : PositiveSource f B) (hs : Decay S.σ A c f)
    (e : Costs F W a B S.σ δ ε A t X)
    (hc : depth c ≤ W.L)
    (hb : β ≤ S.η) (hβ : 2*β ≤ δ) (he : 4*β ≤ ε)
    (hA : 1 ≤ A)
    (hn : 10^4*(K₀*A^C₀) ≤ X) (ha : 10^4*(8^3*A) ≤ X)
    (hw : 10^4*S.W ≤ t) (ht : t ≤ X)
    (hu : X ≤ G)
    (hc' : anchor S U K L K₀ C₀ A + charge β (gross X t) ≤ G) :
    Bound F W f ω c a H G β := by
  have hp := depth_pos c
  constructor
  · intro hx J hj i
    exact (combined m y hf hs e hc (hu.trans hx) hb hβ he hA hn ha hw ht hj i).trans
      (by gcongr)
  intro J hj hr i
  have hL := zero_lt_one.trans_le (m.stage.test.trans m.stage.edge)
  refine (late e y hf hs m.stage.inner (m.stage.depth.trans m.stage.time) hL hβ hj
    (fun z hz => (mul_le_mul_of_nonneg_right (ht.trans hu) hp.le).trans (hr z hz)) i).trans ?_
  have hx := e.large
  have hy := e.range
  have hv : 0 ≤ anchor S U K L K₀ C₀ A := by
    have hk := m.base
    have hh := Sparse.fee_nonneg (U := U) (K := K) S m.cost
    unfold anchor; positivity

  have hm : charge β (16*X) ≤ G := by
    refine le_trans ?_ ((le_add_of_nonneg_left hv).trans hc')
    have ht' : 16*X ≤ gross X t := le_add_of_nonneg_right (by positivity)
    have h₁ := Source.Distant.capacity_pos
    have h₂ := zero_lt_one.trans_le (Equator.Quiet.Profile.Insertion.dyadicCost_ge y.small.1)
    unfold charge
    gcongr
  gcongr

end Distance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
