module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Initial

/-!
# Induction on the difference between the mirror and support radii
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Odd

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

variable {C A q K M : ℝ} {d k b R : ℕ}

/-- Sixth-moment control with no common pointwise bound on the test. -/
def Control (ν : ProbabilityMeasure (SpinConfiguration 2)) (A q : ℝ) (r s : ℕ) : Prop :=
  ∀ (X : Observable) (M : ℝ), Test r X → 0 < M → moment r X ≤ M^6 →
    mirror ν X s ≤ bound A q r s M

def BoundedAt (ν : ProbabilityMeasure (SpinConfiguration 2)) (K q : ℝ) (k r : ℕ) : Prop :=
  ∀ X : Observable, InBox ν r X → Invariant X →
    (∀ σ, X (σ ∘ Neg.neg) = -X σ) →
    ∀ M : ℝ, 0 ≤ M → (∀ σ, |X σ| ≤ M) →
    ∀ s : ℕ, k*r ≤ s → mirror ν X s ≤ K * ((r : ℝ)/s) ^ q * M

theorem upgrade (hν : IsFreeBoundaryState betaChi ν) (hA : 0 < A)
    (hq : 0 ≤ q) (hC : 0 < C) (hc : Price r C)
    (hr : 0 < r) (hk : k ≤ b) (hB : BoundedAt ν K q k r)
    (hd : Small q C d) (hb : 8 * width d ≤ b)
    (ht : 4 * (3 * rate * width d) * (3:ℝ)^q ≤ b) (hK : 4*K*count d^2 ≤ A)
    (hs : b*r ≤ s) (hhalf : Control ν A q r (s/2))
    (hlarge : Control ν A q (width d*r) s) : Control ν A q r s := by
  intro X M hX hM hm
  have hd' := radius_bound d r
  have hs' : 8 * (width d*r) ≤ s := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right r hb).trans hs
  have hh : 2 ≤ s := by omega
  let L := level d M
  let Y := tail L X
  let Z := sparse d r Y
  have hY : Test r Y := hX.high L
  have hZ : Test (width d*r) Z := hY.sparse hν d
  have hlow : Test r (X - Y) := hX.sub hY
  have hpos := (level_pos d hM).le
  have h₁ : mirror ν (X-Y) s ≤ bound A q r s M / 4 :=
    (hB _ (hlow.local _) hlow.invariant hlow.odd L hpos (low_le hpos X)
      s ((Nat.mul_le_mul_right r hk).trans hs)).trans (low_bound hM.le hK r s q)
  have h₂ : mirror ν (Y-Z) s ≤ bound A q r s M / 4 := by
    have h₀ := hhalf Y M hY hM ((hX.high_moment L).trans hm)
    have hp := rate_pos
    exact (sparse_error hν hY hr hs').trans
      ((mul_le_mul_of_nonneg_left h₀ (by positivity)).trans
        (error_bound hA.le hq hM.le hh ht hs))
  have h₃ : mirror ν Z s ≤ bound A q r s M / 4 :=
    (hlarge Z _ hZ (quota_pos d q hM) (sparse_moment hν hC hc hr hX hM hm hd)).trans_eq
      (quota_bound A q r s d M)
  have hX' : InBox ν s X := (hX.local _).enlarge (by omega)
  have hY' : InBox ν s Y := (hY.local _).enlarge (by omega)
  have hZ' : InBox ν s Z := (hZ.local _).enlarge (by omega)
  have he : X = (X - Y) + ((Y - Z) + Z) := by abel
  nth_rw 1 [he]
  refine (add_le hν (hX'.sub hY') ((hY'.sub hZ').add hZ')).trans ?_
  have hh' := add_le hν (hY'.sub hZ') hZ'
  have h0 : 0 ≤ bound A q r s M := by unfold bound; positivity
  linarith only [h₁,h₂,h₃,hh',h0]

/-- At the smaller mirror the induction parameter decreases. At the
original mirror it decreases because the support radius increases. -/
theorem induct (hν : IsFreeBoundaryState betaChi ν) (hA : 0 < A)
    (hq : 0 ≤ q) (hC : 0 < C) (hc : ∀ r : ℕ, 0 < r → Price r C)
    (hk : k ≤ b) (hB : ∀ r : ℕ, R ≤ r → BoundedAt ν K q k r)
    (hd : Small q C d) (hb : 8 * width d ≤ b)
    (ht : 4 * (3 * rate * width d) * (3:ℝ)^q ≤ b) (hK : 4*K*count d^2 ≤ A)
    (hnear : Real.sqrt (2*C) * (b:ℝ)^q ≤ A) (hR : R ≤ r)
    (hr : 0 < r) (hs : r ≤ s) : Control ν A q r s := by
  suffices aux : ∀ m r s : ℕ, s-r = m → R ≤ r → 0 < r → r ≤ s → Control ν A q r s from
    aux _ _ _ rfl hR hr hs
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro r s hm hR hr hs
    rcases le_total s (b*r) with hl | hl
    · intro X M hX hM h₆
      exact (initial hν hC (hc _ hr) hr hX hM h₆ s).trans
        (base_le hq hM.le hnear (hr.trans_le hs) hl)
    have h₁ : 2*r ≤ width d*r := Nat.mul_le_mul_right r (width_ge d)
    have h₂ : 8*(width d*r) ≤ s := by
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right r hb).trans hl
    refine upgrade hν hA hq hC (hc _ hr) hr hk (hB _ hR) hd hb ht hK hl ?_ ?_
    · exact ih (s/2-r) (by omega) _ _ rfl hR hr (by omega)
    · exact ih (s-width d*r) (by omega) _ _ rfl (by omega) (by omega) (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Odd
end
