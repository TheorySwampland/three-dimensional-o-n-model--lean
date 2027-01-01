module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Link.Weight
import Mathlib.Tactic.FieldSimp

/-! The change of price contributes one factor for each old
mark. Split these between the two endpoints and discount only the
new marks of the inserted radial chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Link

open Network Network.Flow Module Finset
open Flow.Slot (Room Mass price point)
open Flow.Mark (Book Space gram panel)
open Flow.Mark.Book (Remote)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries
open QFTInfra.Foundation (Point)
open scoped Topology Classical

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {F : Network.Flow.Frame κ} {q γ : ℝ} {η : Wide}
    {n M : ℕ} {Z : ι → MvPowerSeries ι ℝ}
    {hn : n ≤ M} {ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n}
    {o : F.Tables} {y : (ι → ℝ) → Table.Map F.Tone}

local notation "J" => Jet ℂ n
local notation "Q" => Flow.Slot.Local F q
local notation "E" => Values n (Mass F q)


variable {h : Room F q η γ} (S : Sheet hn ψ h o y)

namespace Sheet

def active (w : Q) := S.rate^count w.val.2 • S.state w

def reading (O : S.Outside) : Space J →ₗ[J] J :=
  (algebraMap ℝ J (S.rate^count O.word.2)) • O.form

theorem unweight {l m k : ℕ} {a b : J} (hr : 1 ≤ S.rate)
    (h : (S.rate⁻¹)^(l+(k+m)) • a = b) :
    (S.rate⁻¹)^k • a = S.rate^l • S.rate^m • b := by
  rw [← h,smul_smul,smul_smul,inv_pow,inv_pow,pow_add S.rate,pow_add S.rate]
  have hh : 0 < S.rate := zero_lt_one.trans_le hr
  congr 1
  field_simp

theorem raw (O : S.Outside) (w : Q) (k : ℕ) :
    (trace hn ψ).diagram o η y (join O.word (Initial.Window.reduced h k w).val) =
      S.chain.read (S.reading O) (S.active w) k := by
  have ht := S.shrunk O w k
  have he : count (Initial.Window.reduced h k w).val.2 = count w.val.2 := count_scale _ _
  rw [count_join,he] at ht
  have hu := S.unweight (l := count O.word.2) (m := count w.val.2) (k := 0)
    (a := (trace hn ψ).diagram o η y (join O.word (Initial.Window.reduced h k w).val))
    (b := S.chain.read O.form (S.state w) k) S.strong (by rw [zero_add]; exact ht)
  rw [pow_zero,one_smul] at hu
  rw [hu,active,reading,Mark.Chain.read,Mark.Chain.read,LinearMap.smul_apply,
    smul_eq_mul,LinearMap.map_smul_of_tower,LinearMap.map_smul_of_tower]
  rw [Algebra.smul_def (R := ℝ) (A := J) (S.rate ^ count O.word.2)]

theorem adjusted (O : S.Outside) (w : Q) (k : ℕ) :
    (S.rate⁻¹)^k • (trace hn ψ).diagram o η y (join O.word
      (Flow.Slot.armLabel h.fit h.upper h.lower k w).val) =
      S.reading O (S.chain.marked k (S.active w)) := by
  have ht := S.marked O w k
  have he : count (Flow.Slot.armLabel h.fit h.upper h.lower k w).val.2 = k + count w.val.2 := by
    change count (Flow.Slot.arm F k w.val).2 = _
    rw [Flow.Slot.arm,count_join,count_ring]
    exact congrArg (k + ·) (count_scale _ _)
  rw [count_join,he] at ht
  rw [S.unweight S.strong ht,active,reading,LinearMap.smul_apply,smul_eq_mul,
    LinearMap.map_smul_of_tower,LinearMap.map_smul_of_tower]
  rw [Algebra.smul_def (R := ℝ) (A := J) (S.rate ^ count O.word.2)]

end Sheet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Link
end
