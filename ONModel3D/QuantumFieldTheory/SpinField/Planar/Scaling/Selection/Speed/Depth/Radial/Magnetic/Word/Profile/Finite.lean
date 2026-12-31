module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Expression
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Panel

/-! Pass to the stationary series of a fixed experiment. Every leg
uses just one of the forecast numerators. The product is averaged with
the full joint density on the terminal alphabet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile

open Finset Filter WordJet PowerSeries Arm
open scoped Topology
variable {σ : Type*} {X α β I : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {l : Filter σ} {k : ℕ}
    {v : FormalMultilinearSeries ℝ ℝ X}
    {p q : σ → X → Direction} {P Q : PowerSeries ℂ}
    {s : Finset α} {f : α → σ → X → Direction} {F : α → PowerSeries ℂ}

namespace Follows

theorem congr (h : Follows l v k p P) (hg : ∀ s, Graded (q s)) (he : p =ᶠ[l] q) :
    Follows l v k q P := by
  refine ⟨hg,fun i hi => (h.limit i hi).congr' ?_⟩
  filter_upwards [he] with s hs
  rw [hs]

theorem mass {a : ℝ} (h : Follows l v k p P) (ha : coeff 0 P = (a:ℂ)) :
    Tendsto (fun s => base (p s)) l (𝓝 a) := by
  have he := h.limit 0 (Nat.zero_le _)
  rw [ha] at he
  have hb (s) := path_mass (v := v) (h.graded s)
  simpa only [Function.comp_def,hb,Complex.ofReal_re,base] using
    (Complex.continuous_re.tendsto _).comp he

theorem normalize (hv : v 0 = 0) {a : ℝ} (h : Follows l v k p P)
    (ha : coeff 0 P = (a:ℂ)) (ha' : 0 < a) :
    Follows l v k (fun s => unitSeries (p s)) (C (Complex.ofReal (a⁻¹)) * P) := by
  have hm := h.mass ha
  refine (mul hv (constant hv (hm.inv₀ ha'.ne')) h).congr
    (fun s => unit_graded (h.graded s)) ?_
  filter_upwards [hm.eventually_ne ha'.ne'] with s hs
  funext x
  rw [unitSeries,ite_eq_right hs]

theorem reciprocal (hv : v 0 = 0) (h : Follows l v k p P) (hp : constantCoeff P ≠ 0) :
    Follows l v k (fun s x => (p s x)⁻¹) P⁻¹ := by
  refine ⟨fun s => (h.graded s).inv,?_⟩
  have he (s) := path_inv hv (h.graded s)
  simp only [he]
  exact h.limit.inv hp

theorem branch (hv : v 0 = 0) (h : Follows l v k p P) (hp : ∀ s x, coeff 0 (p s x) = 1)
    (hQ : coeff 0 Q = 1) (he : ∀ j ≤ k, coeff j (Q*Q) = coeff j P) :
    Follows l v k (fun s x => referenceRoot (p s x)) Q := by
  refine ⟨fun s => (h.graded s).root (hp s),?_⟩
  have hh (s) := path_root hv (h.graded s) (hp s)
  simp only [hh]
  exact h.limit.root (.of_forall fun s => (path_mass (h.graded s)).trans (hp s 0)) hQ he

end Follows

namespace Panel

variable {A : Type} (T : Panel A)
    {g : σ → T.Test → X → Direction} {G : T.Test → PowerSeries ℂ}
    {u : T.Test → ℝ} {V : T.I → PowerSeries ℂ}

def value (u : T.Test → ℝ) (G : T.Test → PowerSeries ℂ) (V : T.I → PowerSeries ℂ)
    (o : T.Ω) (i : T.I) : PowerSeries ℂ :=
  (C (Complex.ofReal ((u (T.marginal o i))⁻¹)) * G (T.marginal o i) * V i)⁻¹ *
    (C (Complex.ofReal ((u (T.marginal o i) * Real.sqrt (u (T.pair i)))⁻¹)) * G (T.marked o i))

def result (u : T.Test → ℝ) (G : T.Test → PowerSeries ℂ) (V : T.I → PowerSeries ℂ) :
    PowerSeries ℂ :=
  ∑ o ∈ T.atoms, G (T.joint o) * ∏ i ∈ T.legs, T.value u G V o i

def Root (k : ℕ) (u : T.Test → ℝ) (G : T.Test → PowerSeries ℂ)
    (V : T.I → PowerSeries ℂ) : Prop :=
  ∀ i ∈ T.legs, coeff 0 (V i) = 1 ∧ ∀ j ≤ k,
    coeff j (V i * V i) = coeff j (C (Complex.ofReal ((u (T.pair i))⁻¹)) * G (T.pair i))

theorem finite (hv : v 0 = 0) (h : ∀ t, Follows l v k (fun s => g s t) (G t))
    (hu : T.Positive u) (hg : ∀ t, coeff 0 (G t) = Complex.ofReal (u t))
    (hV : T.Root k u G V) :
    Follows l v k (fun s => T.series (g s)) (T.result u G V) := by
  refine Follows.sum hv fun o _ => Follows.mul hv (h (T.joint o))
    (Follows.prod hv fun i hi => ?_)
  have hm := hu.margin o i
  have hp := hu.pair i
  have h₁ := (h (T.marginal o i)).normalize hv (hg _) hm
  have h₂ := (h (T.pair i)).normalize hv (hg _) hp
  obtain ⟨h₀,he⟩ := hV i hi
  have hr := h₂.branch hv (fun s => unit_zero ((h (T.pair i)).graded s)) h₀ he
  have hs := (((h (T.marginal o i)).mass (hg _)).mul
    ((h (T.pair i)).mass (hg _)).sqrt).inv₀ (mul_pos hm (Real.sqrt_pos.mpr hp)).ne'
  refine Follows.mul hv ((Follows.mul hv h₁ hr).reciprocal hv ?_)
    (Follows.mul hv (Follows.constant hv hs) (h (T.marked o i)))
  rw [map_mul,map_mul,constantCoeff_C,← coeff_zero_eq_constantCoeff_apply,
    ← coeff_zero_eq_constantCoeff_apply (V i),hg,h₀,mul_one,← Complex.ofReal_mul,
    inv_mul_cancel₀ hm.ne',Complex.ofReal_one]
  exact one_ne_zero

variable [Fintype A] {ι : Type} [Fintype ι] [DecidableEq ι] {b : Module.Basis ι ℝ X}
    {P₀ : ℤ → Letter.Pattern A → MvPowerSeries ι ℝ} {a : Terminal.Arc ι}
    {U : ℤ → Reference.Expansion σ A X}

theorem limit (h : Selection.Layer.Word.Limits l b U P₀) (hv : v 0 = 0)
    (ha : IsLocalHom a) (hr : Residue.Fixed.Represents a (Residue.Fixed.chart b v))
    (j : ℤ) (hu : T.Positive u)
    (hg : ∀ t : T.Test, coeff 0 (target a (P₀ j) t) = Complex.ofReal (u t))
    (hV : T.Root k u (target a (P₀ j)) V) :
    Tracks l k (fun s => path v (T.series (test U s j))) (T.result u (target a (P₀ j)) V) :=
  (T.finite (g := fun s => test U s j) hv
    (fun f => ⟨fun s => test_graded U s j f,test_limit h hv ha hr j f k⟩) hu hg hV).limit

end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile
end
