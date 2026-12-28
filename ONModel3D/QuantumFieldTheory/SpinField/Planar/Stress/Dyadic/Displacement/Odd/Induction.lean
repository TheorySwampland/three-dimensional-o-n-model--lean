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
    {P : Parity}

variable {C A q K M : ℝ} {d k b R : ℕ}

/-- Sixth-moment control with no common pointwise bound on the test. -/
def Control (ν : ProbabilityMeasure (SpinConfiguration 2)) (A q : ℝ) (r s : ℕ)
    (P : Parity := .full) : Prop :=
  ∀ (X : Observable) (M : ℝ), Test r X P → 0 < M → moment r X ≤ M^6 →
    mirror ν X s ≤ bound A q r s M

def BoundedAt (ν : ProbabilityMeasure (SpinConfiguration 2)) (K q : ℝ) (k r : ℕ) : Prop :=
  ∀ X : Observable, InBox ν r X → Invariant X →
    (∀ σ, X (σ ∘ Neg.neg) = -X σ) →
    ∀ M : ℝ, 0 ≤ M → (∀ σ, |X σ| ≤ M) →
    ∀ s : ℕ, k*r ≤ s → mirror ν X s ≤ K * ((r : ℝ)/s) ^ q * M

/-- This condition is tested at the given pair of radii only. -/
def SupBound (ν : ProbabilityMeasure (SpinConfiguration 2)) (K q : ℝ)
    (r s : ℕ) (P : Parity) : Prop :=
  ∀ X : Observable, Test r X P → ∀ M : ℝ, 0 < M → (∀ σ, |X σ| ≤ M) →
    mirror ν X s ≤ bound K q r s M

/-- Known estimates at all smaller differences of the two radii. -/
def Earlier (ν : ProbabilityMeasure (SpinConfiguration 2)) (A q : ℝ)
    (R r s : ℕ) (P : Parity) : Prop :=
  ∀ t l : ℕ, R ≤ t → 0 < t → t ≤ l → l - t < s - r → Control ν A q t l P

theorem upgrade_local (hν : IsFreeBoundaryState betaChi ν) (hA : 0 < A)
    (hq : 0 ≤ q) (hC : 0 < C) (hc : Price r C)
    (hr : 0 < r) (hB : SupBound ν K q r s P)
    (hd : Small q C d) (hb : 8 * width d ≤ b)
    (ht : 4 * (3 * rate * width d) * (3:ℝ)^q ≤ b) (hK : 4*K*count d^2 ≤ A)
    (hs : b*r ≤ s) (hhalf : Control ν A q r (s/2) P)
    (hlarge : Control ν A q (width d*r) s P) : Control ν A q r s P := by
  intro X M hX hM hm
  have hd' := radius_bound d r
  have hs' : 8 * (width d*r) ≤ s := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right r hb).trans hs
  have hh : 2 ≤ s := by omega
  let L := level d M
  let Y := tail L X
  let Z := sparse d r Y
  have hY : Test r Y P := hX.high L
  have hZ : Test (width d*r) Z P := hY.sparse hν d
  have hlow : Test r (X - Y) P := hX.sub hY
  have hpos := (level_pos d hM).le
  have h₁ : mirror ν (X-Y) s ≤ bound A q r s M / 4 :=
    (hB _ hlow L (level_pos d hM) (low_le hpos X)).trans (low_bound hM.le hK r s q)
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
theorem induct_local (hν : IsFreeBoundaryState betaChi ν) (hA : 0 < A)
    (hq : 0 ≤ q) (hC : 0 < C) (hc : ∀ r : ℕ, 0 < r → Price r C)
    (hB : ∀ r s : ℕ, R ≤ r → 0 < r → b*r ≤ s → Earlier ν A q R r s P →
      SupBound ν K q r s P)
    (hd : Small q C d) (hb : 8 * width d ≤ b)
    (ht : 4 * (3 * rate * width d) * (3:ℝ)^q ≤ b) (hK : 4*K*count d^2 ≤ A)
    (hnear : Real.sqrt (2*C) * (b:ℝ)^q ≤ A) (hR : R ≤ r)
    (hr : 0 < r) (hs : r ≤ s) : Control ν A q r s P := by
  suffices aux : ∀ m r s : ℕ, s-r = m → R ≤ r → 0 < r → r ≤ s → Control ν A q r s P from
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
    have he : Earlier ν A q R r s P := by
      intro t l hRt ht htl hlt
      exact ih (l-t) (hlt.trans_eq hm) t l rfl hRt ht htl
    refine upgrade_local hν hA hq hC (hc _ hr) hr (hB r s hR hr hl he) hd hb ht hK hl ?_ ?_
    · exact ih (s/2-r) (by omega) _ _ rfl hR hr (by omega)
    · exact ih (s-width d*r) (by omega) _ _ rfl (by omega) (by omega) (by omega)

theorem BoundedAt.sup (h : BoundedAt ν K q k r) (hk : k*r ≤ s) :
    SupBound ν K q r s .full := by
  intro X hX M hM hbound
  refine h X (hX.local _) (fun O => hX.invariant O (Set.mem_univ _)) ?_ M hM.le hbound s hk
  simpa only [Parity.full_point] using hX.odd

theorem upgrade (hν : IsFreeBoundaryState betaChi ν) (hA : 0 < A)
    (hq : 0 ≤ q) (hC : 0 < C) (hc : Price r C)
    (hr : 0 < r) (hk : k ≤ b) (hB : BoundedAt ν K q k r)
    (hd : Small q C d) (hb : 8 * width d ≤ b)
    (ht : 4 * (3 * rate * width d) * (3:ℝ)^q ≤ b) (hK : 4*K*count d^2 ≤ A)
    (hs : b*r ≤ s) (hhalf : Control ν A q r (s/2))
    (hlarge : Control ν A q (width d*r) s) : Control ν A q r s := by
  exact upgrade_local hν hA hq hC hc hr (hB.sup ((Nat.mul_le_mul_right _ hk).trans hs))
    hd hb ht hK hs hhalf hlarge

theorem induct (hν : IsFreeBoundaryState betaChi ν) (hA : 0 < A)
    (hq : 0 ≤ q) (hC : 0 < C) (hc : ∀ r : ℕ, 0 < r → Price r C)
    (hk : k ≤ b) (hB : ∀ r : ℕ, R ≤ r → BoundedAt ν K q k r)
    (hd : Small q C d) (hb : 8 * width d ≤ b)
    (ht : 4 * (3 * rate * width d) * (3:ℝ)^q ≤ b) (hK : 4*K*count d^2 ≤ A)
    (hnear : Real.sqrt (2*C) * (b:ℝ)^q ≤ A) (hR : R ≤ r)
    (hr : 0 < r) (hs : r ≤ s) : Control ν A q r s := by
  exact induct_local hν hA hq hC hc (fun t l hR _ htl _ =>
    (hB t hR).sup ((Nat.mul_le_mul_right _ hk).trans htl)) hd hb ht hK hnear hR hr hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Odd
end
