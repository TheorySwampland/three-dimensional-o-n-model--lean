module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Spatial

/-! Aggregate the three estimates in one truncation step. The constants
depend on the fixed test bounds. All physical scales enter through
the prediction norm and the radius of the next cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

namespace ContactGrid

variable {n r r' t : ℕ} {b : Spacing} {x : Site}
    {Z : Finset Site} {q : Site → ℝ} {Y : Fin n → Finset Site} {g : Fin n → Site → ℝ}
    {l : Fin n → Fin 2} {R d M P U C L : ℝ} {X H : Observable}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}

variable {r₀ : ℕ} {V : ℝ}

theorem PacketComparison.finish_sum (h : PacketComparison ν z n b R d C r₀)
    (hC : 0 ≤ C) (hX : IsBoundedObservable X) (hs : DependsOn X (box t : Set Site))
    (ht : r₀ ≤ t) (hb : b.val ≤ 1) (hq : CenterBound b Z q P)
    (hg : PacketData b R M Z Y g) (l : Fin n → Fin 2) :
    |cutPairing ν X z b l Z q Y g t| ≤ P * C * M ^ n * prediction X t := by
  have hp := prediction_nonneg X t
  have hm := hg.pos
  unfold cutPairing
  refine (hq.bound (C := C * prediction X t * M ^ n) (by positivity)
    (fun x hx => h.finish hX hs ht hb (hg.region x hx) hg.pos.le hg.size l)).trans_eq ?_
  ring

theorem PacketComparison.extend_sum (h : PacketComparison ν z n b R d C r₀)
    (hC : 0 ≤ C) (hX : IsBoundedObservable X) (hs : DependsOn X (box t : Set Site))
    (ht : r₀ ≤ t) (ht' : t ≤ r) (hr : 0 < r) (hr' : b.val * r ≤ 1)
    (hR : 8 ≤ R) (hd : d < 1) (hq : CenterBound b Z q P)
    (hg : PacketData b R M Z Y g) (l : Fin n → Fin 2) :
    |cutPairing ν X z b l Z q Y g t - cutPairing ν X z b l Z q Y g r| ≤
      P * n * C * M ^ n * prediction X t * (b.val * r) := by
  have hp := prediction_nonneg X t
  have hm := hg.pos
  have hb : 0 < b.val := b.property
  unfold cutPairing
  refine (hq.change (C := n * (C * prediction X t * (M ^ n * (b.val * r)))) (by positivity)
    (fun x hx => h.extend hC hX hs ht ht' hr hr' (hg.region x hx) hR hd hg.pos.le
      hg.size l)).trans_eq ?_
  ring

theorem PacketSquare.restore_sum (hsq : PacketSquare ν z n b R d L) (hL : 0 < L)
    (hX : IsBoundedObservable X) (hU : 0 ≤ U) (hu : ∀ σ, |X σ| ≤ U)
    (hr : 0 < r) (hr' : b.val * r ≤ 1) (hR : 8 ≤ R) (hd : d < 1)
    (hq : CenterBound b Z q P) (hg : PacketData b R M Z Y g) (l : Fin n → Fin 2) :
    |cutPairing ν X z b l Z q Y g r - fullPairing ν X z b l Z q Y g| ≤
      P * n * Real.sqrt L * M ^ n * U * (b.val * r) := by
  have hm := hg.pos
  have hb : 0 < b.val := b.property
  unfold cutPairing fullPairing
  refine (hq.change (C := n * (U * (Real.sqrt L * (M ^ n * (b.val * r))))) (by positivity)
    (fun x hx => hsq.restore hL hX hU hu hr hr' (hg.region x hx) hR hd hg.pos.le
      hg.size l)).trans_eq ?_
  ring

def restoreCost (n : ℕ) (P M C L V U : ℝ) : ℝ :=
  P * n * C * M ^ n + (P * n * Real.sqrt L * M ^ n * U + V * U * P * (Real.sqrt L * M ^ n))

theorem restoreCost_nonneg (n : ℕ) (hP : 0 ≤ P) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hV : 0 ≤ V) (hU : 0 ≤ U) (L : ℝ) :
    0 ≤ restoreCost n P M C L V U := by
  unfold restoreCost
  positivity

theorem restore_step (hc : PacketComparison ν z n b R d C r₀) (hC : 0 < C)
    (hsq : PacketSquare ν z n b R d L) (hL : 0 < L)
    (hv : SpatialBound ν V) (hV : 0 < V) (hU : 0 < U)
    (hX : IsBoundedObservable X) (hs : DependsOn X (box t : Set Site))
    (hH : IsBoundedObservable H) (hs' : DependsOn H (box r : Set Site))
    (hu : ∀ σ, |H σ| ≤ U * prediction X t) (ho : StressParity H)
    (ht : r₀ ≤ t) (ht' : t ≤ r) (hr : 0 < r) (hr' : b.val * r ≤ 1)
    (hR : 8 ≤ R) (hd : d < 1) (hq : CenterBound b Z q P)
    (hg : PacketData b R M Z Y g) (l : Fin n → Fin 2) :
    |cutPairing ν X z b l Z q Y g t| ≤
      restoreCost n P M C L V U * prediction X t * (b.val * r) +
        |cutPairing ν (X - H) z b l Z q Y g r| := by
  have hb := mul_nonneg hU.le (prediction_nonneg X t)
  have h₁ := hc.extend_sum hC.le hX hs ht ht' hr hr' hR hd hq hg l
  have h₂ := hsq.restore_sum hL hH hb hu hr hr' hR hd hq hg l
  have h₃ := hv.pair hV hsq hL hH hs' hb hu ho hr hr' hq hg l
  have e : cutPairing ν X z b l Z q Y g t =
      ((cutPairing ν X z b l Z q Y g t - cutPairing ν X z b l Z q Y g r) +
        ((cutPairing ν H z b l Z q Y g r - fullPairing ν H z b l Z q Y g) +
          fullPairing ν H z b l Z q Y g)) + cutPairing ν (X - H) z b l Z q Y g r := by
    rw [cutPairing_split ν hX hH z b l Z q Y g r]
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
  refine (abs_add_le _ _).trans ((add_le_add h₁
    ((abs_add_le _ _).trans (add_le_add h₂ h₃))).trans_eq ?_)
  unfold restoreCost
  ring

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
