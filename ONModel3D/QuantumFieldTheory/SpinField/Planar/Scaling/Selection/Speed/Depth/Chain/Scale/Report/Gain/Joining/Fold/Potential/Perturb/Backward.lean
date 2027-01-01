module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial.Equation

/-! The marked recurrence sums to the exact finite reverse equation and has its prescribed detector value at every order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb

open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Jet (Run layers Solve Law Fields Laws Solvers factor assemble_forward assemble_backward
  factor_pos factor_le tilt fade maximum maximum_pos following Tame input next_weight)
open Filter Finset Reference MeasureTheory NonGaussian
open Meet.Green (discount discount_pos discount_near)
open Meet.Reading (positive Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects zero_decays)
open Chain.Scale.Report.Gain.Carrier.Spin (Admissible)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Word.Arm (Sampling)
open Real (exp)
open scoped Classical RealInnerProductSpace

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {s m N n k j p t : ℕ}
    {K : Channel (width m) A} {κ γ d r B e C₁ C₂ C₃ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w₀ w : Solvers q S X} {ξ : X}

open Actual.Polynomial (Converges residual)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}
    (z : Jet.Series l R β hc hκ hq hh D hN hs u w₀ r Y F)
    (b : Column l R β hc hκ hq hh D hN hs ξ Y F V T)

open Actual.Jet (curve)

omit [Nonempty A] in
theorem backward {q : ℕ → Letters A} {hq : ∀ i, Lower (q i) κ}
    {Y V : Jet.Field q} {F T : Jet.Law A s} {i : ℕ}
    (h : ∀ n < N, Actual.Interior.defect hc hκ hq (T n) (Jet.layers hκ hq V n) i =
      (source hc hκ hq Y F V T n i).2) (t : ℝ) :
    Polynomial.defect hc hκ (hq i) s (Polynomial.row T N t i,
      Polynomial.field hκ hq V N t i,Polynomial.row T N t (i+1)) =
      (column hc hκ hq Y F V T i N t).2 := by
  have he : (Polynomial.row T N t i,Polynomial.field hκ hq V N t i,Polynomial.row T N t (i+1)) =
      ∑ n : Fin N, t^(n.val+1) • (T n.val i,Jet.point hκ hq V T i n.val) := by
    rw [Polynomial.pair hκ hq V T N t i]
    apply Prod.ext <;> simp only [Polynomial.row,curve,Prod.fst_sum,Prod.snd_sum,
      Prod.smul_fst,Prod.smul_snd]
  rw [he]
  simp only [map_sum,map_smul,column,curve,Prod.snd_sum,Prod.smul_snd]
  exact sum_congr rfl fun n _ => congrArg (fun a => t^(n.val+1) • a) (h n.val n.isLt)

include b in
theorem equations (M : ℕ) :
    ∀ᶠ s in l, ∀ x t,
      (∀ i ≤ 2*R s, Update.Invariant β (Polynomial.field hκ (hq s) (V s x) M t i)) ∧
      (∀ i < 2*R s,
        Polynomial.defect hc hκ (hq s i) (S s) (Polynomial.row (T s x) M t i,
          Polynomial.field hκ (hq s) (V s x) M t i,Polynomial.row (T s x) M t (i+1)) =
        (column hc hκ (hq s) (Y s x) (F s x) (V s x) (T s x) i M t).2) ∧
      (0 < M → Reverse.center D hN (hs s) (Polynomial.row (T s x) M t (R s)) = t • ξ) := by
  have he := (eventually_all_finset (range M)).mpr fun n _ => b.equations n
  filter_upwards [he] with s he x t
  refine ⟨fun i hi => Polynomial.invariant (fun n hn => ((he n (mem_range.mpr hn) x).1 i hi).1) t,
    fun i hi => backward (fun n hn => (he n (mem_range.mpr hn) x).2.1 i hi) t,?_⟩
  intro hm
  rw [Polynomial.row,map_sum]
  simp only [map_smul]
  let a : Fin M := ⟨0,hm⟩
  rw [sum_eq_single a]
  · rw [(he a.val (mem_range.mpr a.isLt) x).2.2]
    simp only [a,ite_true,zero_add,pow_one]
  · intro n _ hn
    have hn' : n.val ≠ 0 := fun hh => hn (Fin.ext hh)
    rw [(he n.val (mem_range.mpr n.isLt) x).2.2,ite_eq_right hn',smul_zero]
  · exact fun hz => (hz (mem_univ _)).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb
end
