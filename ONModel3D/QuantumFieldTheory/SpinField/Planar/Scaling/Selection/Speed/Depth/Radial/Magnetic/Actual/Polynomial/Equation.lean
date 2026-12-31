module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial.Convergence

/-! Exact grading, symmetry, pin and reverse equation for a finite
substitution on every interval of the common moving series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial

open Filter Finset Reference
open Meet.Green (discount discount_pos discount_near)
open Meet.Reading (positive Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects zero_decays)
open Chain.Scale.Report.Gain.Carrier.Spin (Admissible)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Word.Arm (Sampling)
open Jet (Fields Laws Solvers)
open Real (exp)
open scoped Classical RealInnerProductSpace

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {s m N n k j p t : ℕ}
    {K : Channel (width m) A} {κ γ d r B e C₁ C₂ C₃ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y : Fields X q} {F : Laws A X S} {w : Solvers q S X}

namespace Series

variable (h : Jet.Series l R β hc hκ hq hh D hN hs u w r Y F)

include h

theorem equations (M : ℕ) :
    ∀ᶠ s in l, ∀ x t,
      (∀ i ≤ 2*R s, Update.Invariant β (field hκ (hq s) (Y s x) M t i)) ∧
      (∀ i < 2*R s,
        defect hc hκ (hq s i) (S s) (row (F s x) M t i,field hκ (hq s) (Y s x) M t i,
          row (F s x) M t (i+1)) =
        (force hc hκ (hq s) (Y s x) (F s x) M t i).2) ∧
      (0 < M → Reverse.center D hN (hs s) (row (F s x) M t (R s)) = t • x) := by
  have he := (eventually_all_finset (range M)).mpr fun n _ => (h.stage n).equations h.built
  filter_upwards [he] with s he x t
  refine ⟨fun i hi => invariant (fun n hn => ((he n (mem_range.mpr hn) x).1 i hi).1) t,
    fun i hi => backward (fun n hn => (he n (mem_range.mpr hn) x).2.1 i hi) t,?_⟩
  intro hm
  rw [row,map_sum]
  simp only [map_smul]
  let z : Fin M := ⟨0,hm⟩
  rw [sum_eq_single z]
  · rw [(he z.val (mem_range.mpr z.isLt) x).2.2]
    simp only [z,ite_true,zero_add,pow_one]
  · intro n _ hn
    have hn' : n.val ≠ 0 := fun hh => hn (Fin.ext hh)
    rw [(he n.val (mem_range.mpr n.isLt) x).2.2,ite_eq_right hn',smul_zero]
  · exact fun hz => (hz (mem_univ _)).elim

theorem identify (M : ℕ) (s : ℕ) (x : X) (t : ℝ) (i : ℕ) :
    row (F s x) M t i = ∑ n ∈ range M, F s (t • x) n i := by
  rw [row,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun n _ => LinearMap.ext fun f => ?_
  obtain ⟨L,hL⟩ := ((h.built s).backward n.val i).law (u n.val) f
  rw [LinearMap.smul_apply,← hL x,← hL (t • x)]
  exact (show L (fun _ => t • x) = t^(n.val+1) • L (fun _ => x) by
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      L.map_smul_univ (fun _ => t) (fun _ => x)).symm

end Series

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial
end
