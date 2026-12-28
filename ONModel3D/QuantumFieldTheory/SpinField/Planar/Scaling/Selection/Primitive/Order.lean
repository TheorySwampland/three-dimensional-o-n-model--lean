module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Order.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Order.Intertwine

/-! The measured response and the formal drift have the same leading
coefficient along every centered arc. The input identities use the
stationary quotient one degree below the degree being determined. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Terminal

open PowerSeries Selection.Valuation

variable {ι : Type}

def rate (m : ℕ) (f : ι → Series) : Column ι m :=
  fun i => reduction m (derivative (f i))

def velocityJet (m : ℕ) (a : Arc ι) : Column ι m :=
  rate m (fun i => a (MvPowerSeries.X i))

theorem rate_top {m : ℕ} {f : ι → Series} (hf : ∀ i, ∀ l < m+1, coeff l (f i) = 0) :
    TopLayer (rate m f) := by
  intro l hl i
  rw [rate,Probe.truncate_reduction,reduction_zero]
  intro j hj
  rw [coeff_derivative,hf _ _ (Nat.succ_lt_succ (hj.trans_lt hl)),zero_mul]

theorem rate_coeff {m : ℕ} {f g : ι → Series} (he : rate m f = rate m g) (i : ι) :
    coeff (m+1) (f i) = coeff (m+1) (g i) := by
  have h := congrFun he i
  rw [rate,rate,← sub_eq_zero,← map_sub,reduction_zero] at h
  have hc := h m le_rfl
  rw [map_sub,coeff_derivative,coeff_derivative,sub_eq_zero] at hc
  exact mul_right_cancel₀ (show (m:ℂ)+1 ≠ 0 by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) hc

variable [Fintype ι] {F : ι → MvPowerSeries ι ℂ} {G : Response ι}

def linearization (F : ι → MvPowerSeries ι ℂ) (a : Arc ι)
    (m : ℕ) (w : Column ι m) : Column ι m :=
  fun i => ∑ j, reduction m (a (MvPowerSeries.pderiv j (F i))) * w j

theorem rate_force (F : ι → MvPowerSeries ι ℂ) (a : Arc ι) (ha : IsLocalHom a) (m : ℕ) :
    rate m (fun i => a (F i)) = linearization F a m (velocityJet m a) := by
  funext i
  rw [rate,derivative_arc a ha,map_sum]
  exact Finset.sum_congr rfl fun j _ => map_mul _ _ _

/-- The marker H is in the coordinates of the measured response.
D is the infinitesimal scaling generator in those same coordinates.
The velocity identity is required only strictly below order m. -/
def MarkerAlong (F : ι → MvPowerSeries ι ℂ) (G : Response ι) : Prop :=
  ∀ a : Arc ι, IsLocalHom a → ∀ m : ℕ, (∀ i, reduction m (a (F i)) = 0) →
    ∃ D H : Operator ι m, Infinitesimal D ∧ Infinitesimal (H-1) ∧
      TopLayer (H (velocityJet m a) - velocityJet m a) ∧
      (∀ w, H (linearization F a m w) = evolution D (H w)) ∧
      D (velocityJet m a) = rate m (G a)

theorem MarkerAlong.reads (h : MarkerAlong F G)
    (hf : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hg : ∀ a : Arc ι, IsLocalHom a → ∀ i, constantCoeff (G a i) = 0) : Reads F G := by
  intro a ha d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hz i
    cases d with
    | zero =>
      rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,hg a ha]
      by_contra hn
      have hu := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hn)
      have hm := isUnit_of_map_unit a _ hu
      rw [MvPowerSeries.isUnit_iff_constantCoeff,hf] at hm
      exact not_isUnit_zero hm
    | succ m =>
      have hw (j : ι) (l : ℕ) (hl : l < m+1) : coeff l (G a j) = 0 :=
        (ih l hl (fun k r hr => hz k r (hr.trans hl)) j).symm.trans (hz j l hl)
      obtain ⟨D,H,hd,hh,hv,hi,he⟩ := h a ha m
        (fun j => (reduction_zero _ _).mpr fun l hl => hz j l (Nat.lt_succ_of_le hl))
      apply rate_coeff (i := i)
      apply intertwine hd hh hv (rate_top hz) (rate_top hw) _ he
      rw [rate_force F a ha,hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Terminal
end
