module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Admissible
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport.Moment
import Mathlib.Tactic.Abel

/-! Contract finite errors through the posterior and recover a full
comparison from its projection using the raw exponential estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference
open Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Tier (Slim lo)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m k N i j : ℕ} {K : Channel (width m) A} {p q : Letters A}
    {X Y Z : Hilbert p} {hp : ∀ S x, 0 < entries p S x} {hh : Homogeneous p}
    {c C d D e M ε δ : ℝ} {P : Precision}

theorem NormLE.localize (hx : NormLE p k D X)
    (hp : ∀ S x, 0 < entries p S x) (hk : 1 ≤ k) (N : ℕ) :
    NormLE p k D (lo hp N X) :=
  lp_localize hp hk (box N) hx

theorem NormLE.propagate [Nonempty A] (hx : NormLE p k D X)
    (hh : Homogeneous p) (hp : ∀ S x, 0 < entries p S x)
    (ht : K.push p = q) (hk : 1 ≤ k) :
    NormLE q k ((box m).card*D) (advance hh hp ht X) := by
  have hB : NormLE p k ((box m).card*D) (blockSum hh m X) := by
    have hs := NormLE.sum univ hk (fun u _ => hx.shift hh (u : ↥(box m)).val)
    simpa only [blockSum_apply,card_univ,Fintype.card_coe] using hs
  have h := Transport.posterior_moment hp ht (blockSum hh m X) k hk
  refine ⟨h.trans_lt hB.1,le_trans ?_ hB.2⟩
  rw [← toReal_eLpNorm,← toReal_eLpNorm]
  exact ENNReal.toReal_mono hB.1.ne h

theorem NormLE.predict [Nonempty A] (hx : NormLE p k (P.err i) X)
    (hh : Homogeneous p) (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    (ht : K.push p = q) (hk : 1 ≤ k) (hm : ((box m).card:ℝ) ≤ P.H) (N : ℕ) :
    NormLE q k (P.err (i+1)) (lo hq N (advance hh hp ht X)) := by
  rw [← P.err_next]
  exact ((hx.propagate hh hp ht hk).localize hq hk N).mono
    (mul_le_mul_of_nonneg_right hm (P.err_nonneg i))

theorem ApproxShifts.perturb (hy : ApproxShifts hh hp k e M ε Y)
    (hx : NormLE p k δ (X-Y)) (hk : 1 ≤ k) :
    ApproxShifts hh hp k e M (δ+ε) X := by
  obtain ⟨a,B,hB,h⟩ := hy
  exact ⟨a,B,hB,hx.chain h hk⟩

/-- The raw difference and the exact shift primitives have exponential
tails. The remaining small error is only localized once. -/
theorem ApproxShifts.unproject (hx : ApproxShifts hh hp k e M ε (lo hp N X))
    (hy : ApproxShifts hh hp k d D δ Y) (hxy : Slim hp k c C (X-Y))
    (hk : 2 ≤ k) (hc : 0 < c) (hd : 0 < d) :
    ApproxShifts hh hp k e M
      ((C*(1-exp (-c))⁻¹*exp (-(c*N)) + flowCost d D*(1-exp (-d))⁻¹*exp (-(d*N)) +
        (δ+δ))+ε) X := by
  obtain ⟨a,B,hB,h⟩ := hy
  have hk' : 1 ≤ k := by omega
  have hf := flow_slim hh hk hd hB
  have ht : NormLE p k _ (X-Y-lo hp N (X-Y)) := hxy.tail hk hc N
  have hu : NormLE p k _ (flow hh B-lo hp N (flow hh B)) := hf.tail hk hd N
  have ho : lo hp N (Hilbert.tests p).one = (Hilbert.tests p).one := by
    rw [← Feedback.expand_one p (box N)]
    exact fixed_expand hp _ N le_rfl
  refine hx.perturb ?_ hk'
  convert (ht.add hu hk').add (h.sub (h.localize hp hk' N) hk') hk' using 1
  simp only [map_sub,map_add,map_smul,ho]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
