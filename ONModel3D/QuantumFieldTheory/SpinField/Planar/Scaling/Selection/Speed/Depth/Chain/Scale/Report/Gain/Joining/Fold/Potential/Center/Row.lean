module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Center.Mean

/-! Every moving row kills constants on the whole parameter space. Its cost on the unit ball is uniform through the time interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open Meet.Green (discount discount_pos)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (advance)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Actual.Jet (Fields Laws Solvers Engine Stage Tame input following layers factor_pos maximum maximum_pos factor_le)
open Word.Arm (Sampling)
open Real (exp)
open scoped RealInnerProductSpace Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m n k : ℕ}
    {K : Channel (width m) A} {κ r r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w₀ w : Solvers q S X} {ξ : X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}

set_option maxHeartbeats 900000

namespace Center

variable (b : Actual.Jet.Series l R β hc hκ hq hh D hN hs u w₀ r₀ Y F)
    (h : Column l R β hc hκ hq hh D hN hs ξ Y F V T)


include b in
theorem priced (n : ℕ) :
    ∃ j t : ℕ, 2 ≤ j ∧ ∀ γ > (0:ℝ), ∃ B > (0:ℝ), ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ i ≤ 2*R s,
        Reverse.Cost (q s i) j t (B*discount γ (i-R s)) (F s x n i) := by
  obtain ⟨j,t,hj,hb⟩ := (b.stage n).backward b.built
  refine ⟨j,t,hj,fun γ hγ => ?_⟩
  obtain ⟨B,hB,hb⟩ := hb γ hγ _ (maximum_pos (u n))
  exact ⟨B,hB,hb.mono fun _ hb x hx => hb x (factor_le _ _ hx)⟩

include b in
theorem row_zero (n : ℕ) :
    ∀ᶠ s in l, ∀ x, ∀ i ≤ 2*R s, F s x n i 1 = 0 := by
  obtain ⟨j,t,_,hp⟩ := priced b n
  obtain ⟨B,_,hp⟩ := hp 1 one_pos
  filter_upwards [hp] with s hp x i hi
  have he : Actual.Jet.assemble (u n) ((fun x => F s x n i) ∘ (u n).point) x = F s x n i :=
    (b.built s).backward n i (u n) x
  rw [← he,Actual.Jet.assemble,LinearMap.sum_apply]
  refine sum_eq_zero fun j _ => ?_
  rw [LinearMap.smul_apply]
  exact (congrArg (Actual.Jet.basis (u n) j x • ·) (hp _ ((u n).small j) i hi).zero).trans
    (smul_zero _)

def scalar (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ) (F : Laws A X S) (V : Fields X q)
    (s : ℕ) (x : X) (n i : ℕ) : ℝ :=
  mean (positive (hq s i) hκ) (fun j => F s x j i) (fun j => V s x j i) n

def corrected (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ) (F : Laws A X S) (V : Fields X q) :
    Fields X q :=
  fun s x n i => adjust (positive (hq s i) hκ) (fun j => F s x j i) (fun j => V s x j i) n

omit [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem corrected_eq (s : ℕ) (x : X) (n i : ℕ) :
    corrected hκ hq F V s x n i =
      V s x n i - scalar hκ hq F V s x n i • (Hilbert.tests (q s i)).one := rfl

include b in
theorem centered (V : Fields X q) (n : ℕ) :
    ∀ᶠ s in l, ∀ x, ∀ i ≤ 2*R s, scalar hκ hq F (corrected hκ hq F V) s x n i = 0 := by
  filter_upwards [(eventually_all_finset (range n)).mpr fun j _ => row_zero b j] with s hs x i hi
  exact normalize (positive (hq s i) hκ) (F := fun j => F s x j i) (fun j => V s x j i)
    fun j hj => hs j (mem_range.mpr hj) x i hi

end Center

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
