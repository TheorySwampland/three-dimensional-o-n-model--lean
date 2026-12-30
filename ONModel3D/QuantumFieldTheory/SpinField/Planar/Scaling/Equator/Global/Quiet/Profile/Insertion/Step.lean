module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Change

/-! One step in enlarging a source hole. At the inner wall we keep
the local reading signed and pay either one or two factors of the
outer magnetic scale, according to whether the linear term is kept. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open NonGaussian Filter Real Stress.Fixed
open QFTInfra.Foundation (Point)
open Price (Hole)

variable {F : Frame} {q : Hole} {B C A M u v : ℝ} {N : ℕ}
    {f : Point 2 → ℝ} {H : Observable}

theorem Fits.step (h : F.Fits q u) (hν : IsFreeBoundaryState betaChi F.ν)
    (hρ : 0 < F.ρ) (hu : 0 < u) (huv : u ≤ v) (hv : 8*v ≤ 1) (hl : 1 ≤ 8*v*exp F.t)
    (hc : LocalCost F.ν B C N) (hN : N ≤ ⌈8*v*exp F.t⌉₊)
    (hf : PositiveSource f B) (ha : Price.Rate A) (ho : Outside q H M) :
    |F.read f (F.blank u q.x f) (q.value * H) - F.read f (F.blank v q.x f) (q.value * H)| ≤
      A * q.charge * (M * (expense (8*v) * C)) := by
  have hg := hf.blank F v q.x
  have hk := (hf.band F q.x hu huv).toCompactSource
  have hd := h.band_covers hu huv f
  have hb : IsBoundedObservable (F.weight (F.band u v q.x f)-1) :=
    (covered_weight hρ hk).sub (.of_continuous continuous_const)
  rw [read_change (X := q.value * H) hρ (hf.blank F u q.x).toCompactSource hg.toCompactSource
    (q.value_bounded.mul ho.bounded)]
  refine read_guard_mul hν hρ hf.toCompactSource hg.toCompactSource hg.nonneg
    (blank_le hf.nonneg F v q.x) ha q ((h.mono huv).blank_zero hρ (hu.trans_le huv)) ho
    hb ?_ (ringBox_away q ⌈8*v*exp F.t⌉₊) ?_
  · intro σ τ he
    exact congrArg (· - 1) (hd.weight_support hρ hk.integrable he)
  filter_upwards [h.exponential hρ hu huv hv hl hc hN hf hg] with n hn
  exact hn.increment

theorem Fits.linear_step (h : F.Fits q u) (hν : IsFreeBoundaryState betaChi F.ν)
    (hρ : 0 < F.ρ) (hu : 0 < u) (huv : u ≤ v) (hv : 8*v ≤ 1) (hl : 1 ≤ 8*v*exp F.t)
    (hc : LocalCost F.ν B C N) (hN : N ≤ ⌈8*v*exp F.t⌉₊)
    (hf : PositiveSource f B) (ha : Price.Rate A) (ho : Outside q H M) :
    |F.read f (F.blank u q.x f) (q.value * H) - F.read f (F.blank v q.x f) (q.value * H) -
      F.read f (F.blank v q.x f) (q.value * H * F.field (F.band u v q.x f))| ≤
        A * q.charge * (M * (expense (8*v)^2 * C)) := by
  have hg := hf.blank F v q.x
  have hk := (hf.band F q.x hu huv).toCompactSource
  have hd := h.band_covers hu huv f
  have hb : IsBoundedObservable (F.weight (F.band u v q.x f)-1-F.field (F.band u v q.x f)) :=
    ((covered_weight hρ hk).sub (.of_continuous continuous_const)).sub (covered_field hρ hk)
  rw [band,read_linear (X := q.value * H) hρ (hf.blank F u q.x).toCompactSource hg.toCompactSource
    (q.value_bounded.mul ho.bounded)]
  refine read_guard_mul hν hρ hf.toCompactSource hg.toCompactSource hg.nonneg
    (blank_le hf.nonneg F v q.x) ha q ((h.mono huv).blank_zero hρ (hu.trans_le huv)) ho
    hb ?_ (ringBox_away q ⌈8*v*exp F.t⌉₊) ?_
  · intro σ τ he
    exact congrArg₂ (· - ·) (congrArg (· - 1) (hd.weight_support hρ hk.integrable he))
      (hd.field_support hρ hk he)
  filter_upwards [h.exponential hρ hu huv hv hl hc hN hf hg] with n hn
  exact hn.error

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
