module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label.Receiver
import all ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label.Transfer

/-! Cost induction for arbitrary labels, uniformly in the temperature
and in the two actual prices attached to the free state. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label

open MeasureTheory StatisticalMechanics.PhaseDiagram NonGaussian NearLeg.Label Dipole Bridge.Arm
open Dipole.Label (atSites doubles cut_bound)
open Collision (State)
variable {ν : State} {D : Domain} {X Y P N U V R S : List Site}
  {r B C : ℝ} {w : Site → ℝ} {M m n : ℕ} {x : Site}

theorem price_product (hν : Active ν) (h : Bound ν w B C X Y P N)
    (h' : Bound ν w B C U V R S) {t : ℝ}
    (hc : cost w B X Y P N * cost w B U V R S = t) :
    value ν X Y P N * value ν U V R S ≤ C^2 * t := by
  unfold Bound at h h'
  exact (mul_le_mul h h' (hν.corr_nonneg _) ((hν.corr_nonneg _).trans h)).trans_eq
    (by rw [← hc]; ring)

theorem base_level (hν : Active ν) (e : Estimate ν D w r B M)
    (n : ℕ) : Level ν D w B 0 n n.factorial := by
  intro X Y P N hm hn hd hb
  have hx : X = [] := List.length_eq_zero_iff.mp (by omega)
  have hy : Y = [] := List.length_eq_zero_iff.mp (by omega)
  subst X Y
  simp only [List.length_nil,Nat.mul_zero,zero_add] at hb
  have ht := Return.Label.ordinary hν (w := w) P N hb fun x hx y hy =>
    e.pair x (hd.left _ hx) y (hd.right _ hy) (fun h => hd.apart _ hx (h.symm ▸ hy))
  simp only [Bound,value,cost,atSites,doubles,labels_nil,div_one,one_pow,one_mul,
    List.length_nil,Nat.zero_add,pow_zero]
  refine ht.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.factorial_le (by omega : N.length ≤ n)))
    (mul_nonneg (price_nonneg e.nonneg _) (price_nonneg e.nonneg _))

theorem positive_bound (hν : Active ν) (e : Estimate ν D w r B M)
    (g : Previous ν D w B m n C) (hM : m+1 ≤ M)
    (h : Layout D (x::X) Y P N) (hm : X.length + Y.length ≤ m)
    (hn : P.length + N.length ≤ n)
    (hd : 2*(x::X).length + P.length = 2*Y.length + N.length) :
    Bound ν w B (2 * (2*(m:ℝ)+n) * C^2) (x::X) Y P N := by
  obtain ⟨f,hf,hpad,h₁,h₂⟩ := e.insert x Y h.centers h.in_set (by omega)
  have hx := h.pos.center _ List.mem_cons_self
  have hw := e.base x hx
  have hv := e.near x hx _ (hf x hx).1
  have hy := e.mapped hf h.neg.center
  have hz := NearLeg.Label.price_centers e h.neg.center
  let T := cost w B (x::X) Y P N * (r^2)^(Y.length+1)
  have ht : value ν (x::X) Y P N * pad ν f x Y ≤
      (2*(Y.length:ℝ)+N.length) * (C^2 * T) := by
    refine (Return.Label.transfer hν f x X Y P N).trans ?_
    refine (add_le_add (add_le_add (cut_bound (C := C^2*T) ?_) (cut_bound (C := C^2*T) ?_))
      (cut_bound (C := C^2*T) ?_)).trans_eq ?_
    · intro y Z hp
      have hp' : Y.length = Z.length+1 := hp.length_eq
      have he := h.neg.center _ (hp.mem_iff.mpr List.mem_cons_self)
      have hZ := NearLeg.Label.price_centers (Y := Z) e (fun z hZ =>
        h.neg.center z (hp.mem_iff.mpr (List.mem_cons_of_mem _ hZ)))
      have ha := g.level X Z (x::P) (y::N) (by omega) (by simp only [List.length_cons]; omega)
        (h.receiver hp) (by simp only [List.length_cons] at hd ⊢; omega)
      refine price_product hν ha (g.receiver e h hm hf h₂ hp) ?_
      simp only [T,cost,List.length_cons,List.length_nil,price_cons,e.base _ he,hw,hv,hZ,hy,hp',
        pow_add,pow_one,pow_zero,← pow_mul]
      ring
    · intro b Q hp
      have hp' : N.length = Q.length+1 := hp.length_eq
      have ha := g.level X Y (x::P) Q hm (by simp only [List.length_cons]; omega)
        (h.demote.remove hp) (by simp only [List.length_cons] at hd ⊢; omega)
      refine price_product hν ha (g.partner e h hm hf h₁
        (hp.mem_iff.mpr List.mem_cons_self)) ?_
      simp only [T,cost,List.length_cons,List.length_nil,price_cons,hw,hv,hy,hz,price_remove w hp,
        pow_add,pow_one,pow_zero,← pow_mul]
      ring
    · intro b Q hp
      obtain ⟨y,hy',rfl⟩ := List.mem_map.mp (hp.mem_iff.mpr List.mem_cons_self)
      have ha := g.level X Y (f y::x::P) N hm (by simp only [List.length_cons]; omega)
        (h.demote.receive hf hy') (by simp only [List.length_cons] at hd ⊢; omega)
      refine price_product hν ha (g.shift h hm hf hp) ?_
      have hQ := (price_remove w hp).symm.trans hy
      simp only [T,cost,List.length_cons,List.length_nil,price_cons,hw,hv,hz,pow_add,pow_one,
        pow_zero,← pow_mul]
      linear_combination (B^X.length * B^Y.length * B * r * price w P * price w N *
        r * r^Y.length) * hQ
    · rw [List.length_map]
      ring
  have hm' : (Y.length:ℝ) ≤ m := by exact_mod_cast (by omega : Y.length ≤ m)
  have hn' : (N.length:ℝ) ≤ n := by exact_mod_cast (by omega : N.length ≤ n)
  have hb : 2*(Y.length:ℝ)+N.length ≤ 2*(m:ℝ)+n := by linarith only [hm',hn']
  have hr := e.root
  have hcost := cost_nonneg e.nonneg e.charge (x::X) Y P N
  unfold Bound
  apply le_of_mul_le_mul_right _ (show 0 < (r^2)^(Y.length+1) / 2 by positivity)
  refine ((mul_le_mul_of_nonneg_left hpad (show 0 ≤ value ν (x::X) Y P N from
    hν.corr_nonneg _)).trans ht).trans ?_
  refine (mul_le_mul_of_nonneg_right hb (show 0 ≤ C^2*T by unfold T; positivity)).trans_eq ?_
  unfold T
  ring

private theorem successor (hν : Active ν) (e : Estimate ν D w r B M)
    (g : Previous ν D w B m n C) (hM : m+1 ≤ M) :
    Level ν D w B (m+1) n (max C (2 * (2*(m:ℝ)+n) * C^2)) := by
  intro X Y P N hm hn h hb
  cases X with
  | cons x X =>
    exact Bound.mono e (positive_bound hν e g hM h
      (by rw [List.length_cons] at hm; omega) hn hb) (le_max_right _ _)
  | nil =>
    cases Y with
    | cons y Y =>
      exact Bound.mono e (positive_bound hν e g hM h.flip
        (by simp only [List.length_cons,List.length_nil] at hm ⊢; omega)
        (by omega) hb.symm).flip (le_max_right _ _)
    | nil =>
      exact Bound.mono e (g.level _ _ _ _ (by simp) (by omega) h hb) (le_max_left _ _)

theorem uniform (m n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {ν : ProbabilityMeasure (SpinConfiguration 2)} {D w r B M},
      Active ν → Estimate ν D w r B M → m ≤ M → Level ν D w B m n C := by
  induction m generalizing n with
  | zero =>
    exact ⟨n.factorial,by exact_mod_cast Nat.factorial_pos n,
      fun hν e _ => base_level hν e n⟩
  | succ m ih =>
    obtain ⟨C,hC,h⟩ := ih (n+2*m+4)
    exact ⟨_,hC.trans (le_max_left _ _),fun hν e hM =>
      successor hν e ⟨hC,h hν e (by omega)⟩ hM⟩

theorem odd_estimate (m : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {ν : ProbabilityMeasure (SpinConfiguration 2)} {D w r B},
      Active ν → Estimate ν D w r B m →
      ∀ (X Y : List Site) (a b : Site), X.length + Y.length = m → X.length + 1 = Y.length →
        Layout D X Y [a,b] [] →
        corr ν ((labels X / labels Y)^2 * (XY.evaluation a * XY.evaluation b)) ≤
          C * B^m * w a * w b := by
  obtain ⟨C,hC,h⟩ := uniform m 2
  refine ⟨C,hC,?_⟩
  intro ν D w r B hν e X Y a b hm hd hl
  have hv := h hν e le_rfl X Y [a,b] [] hm.le le_rfl hl
    (by simp only [List.length_cons,List.length_nil]; omega)
  simp only [Bound,value,Dipole.Label.atSites,Dipole.Label.doubles,labels_cons,labels_nil,
    div_one,mul_one,cost,hm,price_cons,price_nil] at hv
  exact hv.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label
