module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Link.Cost


/-! No extra growth is paid for the radial compensation. The
new marks carry only nonpositive powers of the price ratio. -/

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

def paid (k : ℕ) : Mass F q →L[ℝ] Mass F q := (S.rate⁻¹)^k • h.advance k

theorem paid_pull (k : ℕ) (f : Table.Map Q) :
    ∃ g, ∀ x, N.eval _ (S.paid k x) f = N.eval _ x g := by
  obtain ⟨g,hg⟩ := arm_pull h k f
  exact ⟨(S.rate⁻¹)^k • g,fun x => by
    rw [paid,_root_.smul_apply,map_smul,_root_.smul_apply,hg,map_smul]⟩

theorem paid_decay : Radial.fast S.paid := by
  obtain ⟨r,hr,C,hc⟩ := arm_decay h
  refine ⟨r,hr,C,fun k => le_trans ?_ (hc k)⟩
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (zero_le_one.trans hr.le) _)
  have hp : 0 < S.rate := zero_lt_one.trans_le S.strong
  rw [paid,norm_smul,Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hp.le) k)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (inv_nonneg.mpr hp.le) (inv_le_one_of_one_le₀ S.strong))

theorem paid_read (c : J) (k : ℕ) (w : Q) (O : S.Outside) :
    Local.read (Radial.graded c (k+1) (S.paid k)
      (Radial.atom (priceAt F q η) (1,w))) (S.table O) =
      S.reading O ((S.chain.weighted (γ • c)).marked k (S.active w)) := by
  let z := Flow.Slot.armLabel h.fit h.upper h.lower k w
  have hu : Radial.graded c (k+1) (S.paid k) (Radial.atom (priceAt F q η) (1,w)) =
      (S.rate⁻¹)^k • Power.pure ((γ • c)^(k+1)) (point η z) := by
    rw [← marked_pure h c k w,Radial.graded,Radial.graded,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,← map_smul]
    rfl
  have hs (v : E) (f : Values n (Table.Map Q)) (r : ℝ) :
      Local.read (r • v) f = r • Local.read v f := by
    refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℝ _).mp fun L => ?_)
    rw [map_sub,map_smul,← Radial.observe_eq,← Radial.observe_eq,map_smul,sub_self]
  rw [hu,hs,table,point_read h S.analytic,Mark.Chain.weighted_marked,map_smul,smul_eq_mul,
    ← smul_mul_assoc,S.adjusted,mul_comm]

end Sheet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Link
end
