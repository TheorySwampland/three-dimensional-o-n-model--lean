module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Stationary.Defect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Germ
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Generator

/-! Equality modulo the stationary ideal gives simultaneous real identities on one neighborhood of the actual stationary locus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Letter.Stationary
open Filter Module Terminal Residue Residue.Fixed
open UniqueCFT.Rigidity.Arc (complexSeries scalar)
open Letter.Period.Magnetic.Germ (formal formal_sub)
open scoped Topology

variable {κ ι Λ : Type} [Fintype κ] [Fintype ι] [DecidableEq ι]
    {Z : ι → MvPowerSeries ι ℝ} {g : κ → (ι → ℝ) → ℝ}
    {Y : Λ → MvPowerSeries ι ℝ} {x y : Λ → (ι → ℝ) → ℝ}

def Realizes (Z : ι → MvPowerSeries ι ℝ) (p : MvPowerSeries ι ℝ)
    (f : (ι → ℝ) → ℝ) : Prop :=
  AnalyticAt ℝ f 0 ∧ complexSeries ι p - scalar f ∈ forceIdeal (fun i => complexSeries ι (Z i))

theorem Realizes.difference {p : MvPowerSeries ι ℝ} {f k : (ι → ℝ) → ℝ}
    (hf : Realizes Z p f) (hk : Realizes Z p k) :
    scalar (fun z => f z - k z) ∈ forceIdeal (fun i => complexSeries ι (Z i)) := by
  have h := sub_mem hk.2 hf.2
  rw [sub_sub_sub_cancel_left] at h
  change complexSeries ι (formal (fun z => f z - k z)) ∈ _
  rw [formal_sub hf.1 hk.1,map_sub]
  exact h

theorem vanishes (hi : Generates (fun i => complexSeries ι (Z i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0)
    (hx : ∀ i, Realizes Z (Y i) (x i)) (hy : ∀ i, Realizes Z (Y i) (y i)) :
    Reference.Vanishes (fun z => fun i => g i z) (fun i z => x i z - y i z) := by
  intro c hc h₀ hs i
  let b := Pi.basisFun ℝ ι
  have hb (z : ι → ℝ) : b.equivFunL z = z := by
    change (Pi.basisFun ℝ ι).equivFun z = z
    rw [Pi.basisFun_equivFun]
    rfl
  obtain ⟨v,hv⟩ := hc
  obtain ⟨a,ha,hr⟩ := exists_arc (chart_zero b hv h₀)
  have he := (hi.arc hg hv h₀ ha hr).mpr (by simpa only [hb] using hs)
  have ht := (hi.test a.toRingHom).mp he
  have hm : Ideal.span (Set.range fun j => scalar (g j)) ≤ RingHom.ker a.toRingHom :=
    Ideal.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact ht j)
  have hu : a (scalar (fun z => x i z - y i z)) = 0 :=
    hm ((hi _).mpr (mem_forceIdeal.mp ((hx i).difference (hy i))))
  have hz := (scalar_arc hv h₀ ha hr ((hx i).1.sub (hy i).1)).mp hu
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [hz] with t h
  simp only [Pi.sub_apply,hb] at h
  simp [h,FormalMultilinearSeries.coeff]

theorem identity (hi : Generates (fun i => complexSeries ι (Z i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0)
    (hz : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0)
    (hx : ∀ i, Realizes Z (Y i) (x i)) (hy : ∀ i, Realizes Z (Y i) (y i))
    (ha : ∀ᶠ z in 𝓝 0, ∀ i, AnalyticAt ℝ (x i) z ∧ AnalyticAt ℝ (y i) z) :
    ∀ᶠ z in 𝓝 0, (fun i => g i z) = 0 → ∀ i, x i z = y i z := by
  have h₀ : (fun i => g i 0) = 0 := funext (hi.zero fun i => by
    rw [UniqueCFT.Rigidity.Arc.complexSeries_constant,hz,Complex.ofReal_zero])
  have h := Prepare.identity hg h₀ (vanishes hi hg hx hy)
    (ha.mono fun _ h i => (h i).1.fun_sub (h i).2)
  exact h.mono fun _ he hv i => sub_eq_zero.mp (he hv i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
