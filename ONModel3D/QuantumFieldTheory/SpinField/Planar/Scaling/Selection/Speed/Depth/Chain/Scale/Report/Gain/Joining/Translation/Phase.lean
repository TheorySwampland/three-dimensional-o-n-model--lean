module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Readout.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Translate.Polynomial
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Translate.Polynomial
import Mathlib.Tactic.Linarith

/-! A bounded microscopic coefficient cannot retain a phase whose sufficiently high differences vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

abbrev Test (A : Type) := (Site → A) → ℝ

abbrev Series (A : Type) := ℕ → Test A → ℝ

variable {A : Type}

/-- Coefficientwise translation invariance on every finite reading. -/
def Invariant (W : Series A) (k : ℕ) : Prop :=
  ∀ {V : Finset Site} {f : Test A}, Reads V f →
    ∀ a : Site, W k (f ∘ Reference.shift a) = W k f

def Bounded (W : Series A) : Prop :=
  ∀ {V : Finset Site} {f : Test A}, Reads V f →
    ∀ k, ∃ C : ℝ, ∀ z : Site, |W k (f ∘ Reference.shift z)| ≤ C

def phase (W : Series A) (k : ℕ) (f : Test A) (a z : Site) : ℝ :=
  W k (f ∘ Reference.shift (z+a)) - W k (f ∘ Reference.shift z)

/-- All translates use a common sequence of removed weights and a common
order of differencing. The order may depend on the observable and degree. -/
def Removed (D : Site → ℝ) (a : Site) : Prop :=
  ∃ (d : ℕ → Site → ℝ) (p : ℕ),
    (∀ z, Tendsto (fun m => d m z) atTop (𝓝 (D z))) ∧
    ∀ z, Tendsto (fun m => ((fwdDiff a)^[p] (d m)) z) atTop (𝓝 0)

private theorem difference_limit {D : Site → ℝ} {d : ℕ → Site → ℝ}
    (h : ∀ z, Tendsto (fun m => d m z) atTop (𝓝 (D z))) (a : Site) (p : ℕ) (z : Site) :
    Tendsto (fun m => ((fwdDiff a)^[p] (d m)) z) atTop (𝓝 (((fwdDiff a)^[p] D) z)) := by
  induction p generalizing z with
  | zero => exact h z
  | succ p ih =>
    simp only [Function.iterate_succ_apply',fwdDiff]
    exact (ih (z+a)).sub (ih z)

theorem Removed.zero {D : Site → ℝ} {a : Site} (h : Removed D a) :
    ∃ p, (fwdDiff a)^[p] D = 0 := by
  obtain ⟨d,p,hd,hp⟩ := h
  exact ⟨p,funext fun z => tendsto_nhds_unique (difference_limit hd a p z) (hp z)⟩

private theorem along (p : ℕ) (a : Site) (f : Site → ℝ) :
    (fwdDiff (1:ℕ))^[p] (fun n => f (n • a)) = fun n => ((fwdDiff a)^[p] f) (n • a) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    funext n
    simp only [Function.iterate_succ_apply',ih,fwdDiff,add_smul,one_smul]

private theorem bounded_constant {f : ℕ → ℝ} {C : ℝ} {p : ℕ} (h : (fwdDiff 1)^[p] f = 0)
    (hb : ∀ j, |f j| ≤ C) : f 1 = f 0 := by
  obtain ⟨P,hP⟩ := Return.Local.polynomial_of_forwardDiff h
  have hdeg : P.natDegree = 0 := by
    by_contra hne
    have hp : 0 < P.degree := lt_of_not_ge fun hd =>
      hne (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hd)
    have ht : Tendsto (fun i : ℕ => ‖P.eval (i:ℝ)‖) atTop atTop :=
      P.tendsto_norm_atTop hp (tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop)
    obtain ⟨n,hn⟩ := (ht.eventually_gt_atTop C).exists
    rw [← hP, Real.norm_eq_abs] at hn
    exact hn.not_ge (hb n)
  rw [hP,hP,Polynomial.eq_C_of_natDegree_eq_zero hdeg,
    Polynomial.eval_C,Polynomial.eval_C]

theorem invariant (W : Series A) (hb : Bounded W)
    (h : ∀ k, (∀ j < k, Invariant W j) → ∀ {V : Finset Site} {f : Test A}, Reads V f →
      ∀ a : Site, Removed (phase W k f a) a) (k : ℕ) :
    Invariant W k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro V f hf a
    obtain ⟨p,hp⟩ := (h k ih hf a).zero
    obtain ⟨C,hC⟩ := hb hf k
    let F := fun z => W k (f ∘ Reference.shift z)
    have hz : (fwdDiff a)^[p+1] F = 0 := by
      rw [Function.iterate_succ_apply]
      exact hp
    have he := bounded_constant (f := fun n : ℕ => F (n • a)) (p := p+1)
      (by rw [along,hz]; rfl) (fun n => hC _)
    rw [one_smul,zero_smul] at he
    have h0 : Reference.shift (A := A) 0 = id := by
      funext w j
      simp [Reference.shift]
    simpa only [F,h0,Function.comp_id] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
