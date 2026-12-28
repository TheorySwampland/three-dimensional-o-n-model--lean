module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral.Fit

/-! The ordinary radial resolution is equivalent to a family of
finite linear inequalities. The unit vacuum appears only in the
singlet. The spin-zero singlet threshold is part of the allowed
support and need not be attained by an atom. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral

open Critical Critical.Interaction Filter MeasureTheory
open Crossing (Sector Spectrum Resolution)
open Length (Band)
open Finsupp (linearCombination single)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Band}
    {Δ e : ℝ} {μ : Spectrum}

def residual (P : FieldLaw 2) (Δ : ℝ) (g : Sector) (i : Node) : ℝ :=
  ordinate P Δ g (pointAt i) - (if g = .singlet then 1 else 0)

def PositiveAt (P : FieldLaw 2) (Δ e : ℝ) : Prop :=
  ∀ g, Positive g e (residual P Δ g)

theorem fits_iff (h : Realization S b a z P) (hS : IsRawField S)
    (hs : Scales P Δ) : Fits (residual P Δ) μ ↔ Resolution (componentKernel P 4) Δ μ := by
  rw [← test_iff h hS hs]
  constructor
  · intro hf
    refine ⟨hf.envelope,?_⟩
    intro g w hw k
    let i : Node := .inl ⟨w,hw⟩
    have hi : ordinate P Δ g w = Crossing.Spectrum.value μ w g := by
      change ordinate P Δ g (pointAt i) = Crossing.Spectrum.value μ (pointAt i) g
      rw [Crossing.Spectrum.value,(hf g i).2,residual]
      ring
    have ht := ((raw_limit h hS hs g (probes_interior hw)).sub_const
      (Crossing.Spectrum.value μ w g)).abs
    rw [hi,sub_self,abs_zero] at ht
    exact ⟨b,a,z,h,(ht.eventually_le_const (by positivity : 0 < 1/(k+1:ℝ))).frequently⟩
  · intro ht g i
    refine ⟨ht.1.integrable (node_interior i) g,?_⟩
    rw [residual,ht.eq h hS hs g (node_interior i),Crossing.Spectrum.value]
    ring

theorem positive_iff (h : Realization S b a z P) (hS : IsRawField S)
    (hs : Scales P Δ) :
    PositiveAt P Δ e ↔ ∃ μ : Spectrum, Resolution (componentKernel P 4) Δ μ ∧
      Crossing.Spectrum.SpinBound μ ∧ ∀ᵐ x ∂μ .singlet, e ≤ x.1 := by
  constructor
  · intro hp
    obtain ⟨μ,hf,hb,he⟩ := exists_fit hp
    exact ⟨μ,(fits_iff h hS hs).mp hf,hb,he⟩
  · rintro ⟨μ,hr,hb,he⟩
    exact ((fits_iff h hS hs).mpr hr).positive hb he

/-! Integer coefficients suffice. Round a large multiple of a real
combination down and pay for each rounding error with two real-radius
modes. The correction has a fixed cost independent of the multiple. -/

def expand (d : Node →₀ ℤ) : Node →₀ ℝ :=
  ∑ i ∈ d.support, single i (d i : ℝ)

theorem expand_apply {M : Type} [AddCommGroup M] [Module ℝ M] (f : Node → M)
    (d : Node →₀ ℤ) :
    linearCombination ℝ f (expand d) = linearCombination ℤ f d := by
  rw [expand,map_sum,Finsupp.linearCombination_apply ℤ d,Finsupp.sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finsupp.linearCombination_single,Int.cast_smul_eq_zsmul]

private theorem at_point (R : Type) [Semiring R] [Module R ℝ]
    (d : Node →₀ R) {g : Sector} {e : ℝ} (x : region g e) :
    linearCombination R mode d x = linearCombination R (fun i => mode i x) d := by
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply]

private theorem rounding (a t : ℝ) : |(⌊a⌋ : ℝ) * t - a * t| ≤ |t| := by
  rw [← sub_mul,abs_mul]
  refine mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨?_,?_⟩)
  · linarith only [Int.lt_floor_add_one a]
  · linarith only [Int.floor_le a]

theorem integer_iff {g : Sector} {p : Node → ℝ} : Positive g e p ↔
    ∀ d, 0 ≤ linearCombination ℤ (mode (g := g) (e := e)) d →
      0 ≤ linearCombination ℤ p d := by
  constructor
  · intro h d hd
    rw [← expand_apply] at hd ⊢
    exact h _ hd
  intro h c hc
  choose a b ha hb using surrounding
  let j (i : Node) : Node := .inr (false,a i)
  let k (i : Node) : Node := .inr (true,b i)
  let d (n : ℕ) : Node →₀ ℤ := ∑ i ∈ c.support,
    (single i ⌊(n : ℝ) * c i⌋ + single (j i) 1 + single (k i) 1)
  have hd (n : ℕ) (f : Node → ℝ) : linearCombination ℤ f (d n) =
      ∑ i ∈ c.support, ((⌊(n:ℝ) * c i⌋ : ℝ) * f i + f (j i) + f (k i)) := by
    simp only [d,map_sum,map_add,Finsupp.linearCombination_single,zsmul_eq_mul,Int.cast_one,one_mul]
  have hpos (n : ℕ) : 0 ≤ linearCombination ℤ p (d n) := by
    apply h
    intro x
    have hh : 0 ≤ linearCombination ℝ mode c x := hc x
    change 0 ≤ linearCombination ℤ mode (d n) x
    rw [at_point,hd]
    rw [at_point,Finsupp.linearCombination_apply,Finsupp.sum] at hh
    refine (mul_nonneg (Nat.cast_nonneg n) hh).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [smul_eq_mul,← mul_assoc]
    have hu : |mode i x| ≤ mode (j i) x + mode (k i) x :=
      mode_majorant (ha i) (hb i) x
    linarith only [hu,(abs_le.mp (rounding ((n:ℝ)*c i) (mode i x))).1]
  let B := ∑ i ∈ c.support, (|p i| + p (j i) + p (k i))
  have hup (n : ℕ) : 0 ≤ (n:ℝ) * linearCombination ℝ p c + B := by
    refine (hpos n).trans ?_
    rw [hd, Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum]
    unfold B
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [smul_eq_mul,← mul_assoc]
    linarith only [(abs_le.mp (rounding ((n:ℝ)*c i) (p i))).2]
  by_contra! hn
  obtain ⟨n,hb⟩ := exists_nat_gt (B / -linearCombination ℝ p c)
  linarith only [hup n,(div_lt_iff₀ (neg_pos.mpr hn)).mp hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral
end
