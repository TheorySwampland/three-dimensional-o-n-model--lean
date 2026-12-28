module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Isolate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Frozen

/-! Combine the first-order freezing error, the second near leg estimate
and restoration for a local observable of fixed tensor parity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

namespace ContactGrid

variable {n t₀ j : ℕ} {bottom : Bool} {b : Spacing} {a : ℕ → Spacing}
    {f : Fin (n+1) → SpinTest 2} {A : Point 2 → Tensor} {M P R C d ζ σ F J : ℝ}
    {Z Y : Finset Site} {q : Site → ℝ} {l : Fin (n+1) → Fin 2} {i : Fin (n+1)}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing} {X : Observable}

def legPairing (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : Observable)
    (z : Spacing → Spacing) (b : Spacing) {m : ℕ} (f : Fin m → SpinTest 2)
    (l : Fin m → Fin 2) (j : ℕ) (bottom : Bool) (i : Fin m)
    (Z : Finset Site) (q : Site → ℝ) (Y : Finset Site) : ℝ :=
  centerAverage b Z q (fun x =>
    packetMoment ν X z b l x (fun _ => Y) (legWeight b f l j bottom i x))

def activeWeight (b : Spacing) (q : Site → ℝ) (f : Fin (n+1) → SpinTest 2)
    (l : Fin (n+1) → Fin 2) (i : Fin (n+1)) (x : Site) : ℝ :=
  q x * f i (position b x) (l i)

theorem CenterBound.active (hq : CenterBound b Z q P) (hf : TestBound f M)
    (l : Fin (n+1) → Fin 2) (i : Fin (n+1)) :
    CenterBound b Z (activeWeight b q f l i) (P * M) :=
  hq.mul hf.pos (fun _ => hf.size _ _ _)

theorem isolated_average (hy : Supports b R f A Z Y) (hb : b.val ≤ 1)
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : Observable) (z : Spacing → Spacing)
    (q : Site → ℝ) (l : Fin (n+1) → Fin 2) (j : ℕ) (bottom : Bool) (i : Fin (n+1)) (r : ℕ) :
    centerAverage b Z q (fun x =>
      packetMoment ν X z b l x (fun _ => Y) (isolatedWeight b f l j bottom i x r)) =
    cutPairing ν (X * radialWindow z b j bottom (l i)) z b (l ∘ i.succAbove) Z
      (activeWeight b q f l i) (fun _ => Y) (otherWeight b f l i) r := by
  unfold cutPairing centerAverage
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [isolated_moment hb (hy.covers x hx), activeWeight, mul_assoc]

def pairingCost (m t₀ : ℕ) (C P M F J σ : ℝ) : ℝ :=
  P * (((m : ℝ) + 1) * C * (2*M)^m) + F * J * ((t₀ : ℝ) + 5)^σ

theorem pairingCost_pos (m t₀ : ℕ) (hC : 0 < C) (hP : 0 < P) (hM : 0 < M)
    (hF : 0 < F) (hJ : 0 < J) (σ : ℝ) :
    0 < pairingCost m t₀ C P M F J σ := by
  unfold pairingCost
  positivity

theorem legPairing_bound (h : LayerEstimate ν X z (n+1) b R d ζ C j bottom)
    (hr : Restored ν z n b R σ M (P*M) F t₀) (hC : 0 < C) (hF : 0 < F) (hJ : 0 < J)
    (hσ : 0 < σ) (hs : σ < 1) (hd : d < 1) (hR : 8 * ((t₀ : ℝ) + 5) ≤ R)
    (hb : b.val ≤ shellSize j) (hf : TestBound f M) (hy : Supports b R f A Z Y)
    (hq : CenterBound b Z q P) (hX : IsBoundedObservable X) (ho : StressParity X)
    (ht : DependsOn X (box (firstCube t₀ b j) : Set Site))
    (hp : prediction (shellSize j ^ (d + ζ) •
      (X * radialWindow z b j bottom (l i))) (firstCube t₀ b j) ≤ J) :
    |legPairing ν X z b f l j bottom i Z q Y| ≤
      pairingCost (n+1) t₀ C P M F J σ * shellSize j ^ (σ - d - ζ) := by
  have hm := hf.pos
  have hP := hq.pos
  have hu := shellSize_pos j
  have hR' : 2 ≤ R := by linarith only [hR, Nat.cast_nonneg (α := ℝ) t₀]
  let E := ((↑(n+1 : ℕ) : ℝ) + 1) * C * (2 * M) ^ (n+1)
  have hE : 0 < E := by unfold E; positivity
  have hsmall := Real.rpow_le_rpow_of_exponent_ge hu (shellSize_le_one j)
    (show σ - d - ζ ≤ 1 - d - ζ by linarith)
  let r := firstCube t₀ b j
  let V := fun x => packetMoment ν X z b l x (fun _ => Y) (isolatedWeight b f l j bottom i x r)
  have h₁ : |legPairing ν X z b f l j bottom i Z q Y - centerAverage b Z q V| ≤
      P * (E * shellSize j ^ (1 - d - ζ)) := by
    unfold legPairing
    refine hq.change (by positivity) (fun x hx => ?_)
    exact h.reduce hX hf hb hR' (hy.region hx) (firstCube_large t₀ b j)
      (firstCube_region hb hR) hd hC.le l i
  have h₂ : |centerAverage b Z q V| ≤ F * J * ((t₀ : ℝ) + 5)^σ * shellSize j^(σ - d - ζ) := by
    unfold V
    rw [isolated_average hy (hb.trans (shellSize_le_one j))]
    exact hr.radial hF hσ hb hX ho ht hJ hp (hq.active hf l i) (hy.packetData hf l i)
      (l ∘ i.succAbove)
  rw [← sub_add_cancel (legPairing ν X z b f l j bottom i Z q Y) (centerAverage b Z q V)]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [pairingCost, add_mul]
  refine add_le_add_left ?_ _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left hsmall (mul_pos hP hE).le

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
