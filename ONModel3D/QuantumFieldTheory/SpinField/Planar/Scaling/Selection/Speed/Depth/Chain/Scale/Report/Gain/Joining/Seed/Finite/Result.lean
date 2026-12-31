module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Finite.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Average.Line

/-! Pass from weighted finite experiments to a single microscopic initial
potential. The trial and moment estimates concern the same layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Seed

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (positive project fiber Hilbert)
open Recovery.Letter (Word)
open Meet.Restart
open Reflect (windowField)
open Reflect.Trial (Admissible payment)
open Real (exp log)
open scoped Classical Topology

open Reflect (partialField)
open Reflect.Trial (payment_mono payment_scale payment_sum)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {p : Letters A} {L M m n R N r k : ℕ} {c d D κ η : ℝ}
    {t : Tariff} {F : LocalArray A} {v : Site}

variable {ι : Type*} {l : Filter ι} {q : ι → Table A} {Y : ι → LocalArray A}

def Trials (l : Filter ι) (q : ι → Table A) (Y : ι → LocalArray A) (t : Tariff) : Prop :=
  ∀ v L, t.start ≤ L → ∀ R, t.core*L^4 ≤ R →
    ∀ᶠ i in l, ∀ B : ℝ, 1 ≤ B → ∀ ξ : Word A (8*R) → Word A (8*R) → ℝ,
      Eligible (q i) v (t.M*L^4) (2*R) (3*R+2*L) B ξ →
      charge (q i) (Y i) v L (3*R+2*L) ξ ≤ B*t.price L R

theorem initial [l.NeBot] (hq : Arrives l q p) (hp : ∀ S x, 0 < entries p S x)
    (hk : 0 < k) (hd : 0 < d) (hD : 0 ≤ D)
    (hm : Moments l q Y k d D) (ht : Trials l q Y t) :
    ∃ f, Trial.Whole p f t.M t.core t.start t.K t.k t.c ∧
      Decays p k (d/2) (D*(1-exp (-(d/2)))⁻¹) f := by
  let u := Ultrafilter.of l
  have hu : (u : Filter ι) ≤ l := Ultrafilter.of_le _
  obtain ⟨F,hF⟩ := Arrives.extract u hu hq hp hk hm
  have hq' : Arrives (u : Filter ι) q p := fun v r x => (hq v r x).mono_left hu
  have hm' : Moments (u : Filter ι) q Y k d D := fun v r => (hm v r).filter_mono hu
  have h : Valid p t k (d/2) (D*(1-exp (-(d/2)))⁻¹) F :=
    ⟨hq'.tail hp hk hd hD hm' hF,fun v L hL R hR =>
      hq'.bill hp hF ((ht v L hL R hR).filter_mono hu)⟩
  exact h.average hp hk (half_pos hd)

end Seed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
