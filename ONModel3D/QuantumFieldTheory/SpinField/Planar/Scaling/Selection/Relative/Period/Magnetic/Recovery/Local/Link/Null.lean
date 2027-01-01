module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Link.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Link.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Chart


/-! The actual inner state includes one positive price per mark. Work in the linear span of observations that annihilate one graph measure, keeping the higher price in every atomic equality. -/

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


open Full (Normal tests testAt)

def vanish (v : E) : Submodule J (Space J →ₗ[J] J) where
  carrier := {V | ∃ f : Mass F q → J, Normal (tests F q) f ∧
    (∀ w : Q, f (point η w) = V (S.active w)) ∧
    (∑ i, f (v i) * basis n i) = 0}
  zero_mem' := by
    refine ⟨fun _ => 0,fun T => ⟨0,Submodule.zero_mem _,fun x => by
      rw [map_zero,_root_.zero_apply]⟩,fun _ => rfl,by simp⟩
  add_mem' := by
    rintro V W ⟨f,hf,hx,he⟩ ⟨g,hg,hy,hu⟩
    refine ⟨fun x => f x + g x,?_,fun w => by dsimp only; rw [hx,hy,LinearMap.add_apply],
      by simp only [add_mul,sum_add_distrib,he,hu,add_zero]⟩
    intro T
    obtain ⟨a,ha,ht⟩ := hf T
    obtain ⟨b,hb,hs⟩ := hg T
    exact ⟨a+b,Submodule.add_mem _ ha hb,
      fun x => by rw [map_add,ht,hs,_root_.add_apply]⟩
  smul_mem' := by
    rintro c V ⟨f,hf,hx,he⟩
    refine ⟨fun x => f x * c,hf.mul c,fun x => ?_,?_⟩
    · dsimp only
      rw [hx,LinearMap.smul_apply,smul_eq_mul,mul_comm]
    simp_rw [mul_right_comm (f _) c]
    rw [← sum_mul,he,zero_mul]

theorem socket_value (O : S.Outside) (w : Q) :
    testAt (S.probes O.word) (point η w) = S.reading O (S.active w) := by
  have ht := S.book.state_eq S.form S.dual S.printed
    (O.remote.join h.fit h.upper w.property)
    (Flow.Slot.tuned_join F O.remote.tuned w.property.2.1)
  rw [S.book.socket_read S.form S.dual h.fit h.upper O.remote w.property O.socket] at ht
  rw [count_join] at ht
  have hu := S.unweight (l := count O.word.2) (m := count w.val.2) (k := 0)
    (a := (trace hn ψ).diagram o η y (join O.word w.val)) (b := O.form (S.state w))
    S.strong (by rw [zero_add]; exact ht)
  rw [pow_zero,one_smul] at hu
  rw [probes,(Full.chart hn ψ h.fit.one h.upper η o S.analytic).point_eq]
  change (trace hn ψ).diagram o η y _ = _
  rw [hu,active,reading,LinearMap.smul_apply,smul_eq_mul,LinearMap.map_smul_of_tower]
  rw [Algebra.smul_def (R := ℝ) (A := J) (S.rate ^ count O.word.2)]

theorem vanish_iff (v : E) (O : S.Outside) :
    S.reading O ∈ S.vanish v ↔ pair (S.probes O.word) v = 0 := by
  have ht := Full.normal_test ((Full.chart hn ψ h.fit.one h.upper η o S.analytic).normal O.word)
  constructor
  · rintro ⟨f,hf,hx,he⟩
    have hh : testAt (S.probes O.word) = f :=
      ht.ext hf (Full.points F q η) fun w => (S.socket_value O w).trans (hx w).symm
    rw [Full.pair_sum,hh,he]
  exact fun he => ⟨testAt (S.probes O.word),ht,S.socket_value O,(Full.pair_sum _ _).symm.trans he⟩

set_option maxHeartbeats 1200000 in
theorem plain {v : E} {O : Family} (ho : Remote F O) (hp : Plain O)
    (hv : pair (S.probes O) v = 0) : Mark.view S.form O ∈ S.vanish v := by
  let Z : S.Outside := ⟨O,ho,Mark.view S.form O,S.book.socket_plain S.form S.dual h.fit ho hp⟩
  have hz := (S.vanish_iff v Z).mpr hv
  have hh : count Z.word.2 = 0 := Finset.sum_eq_zero fun i _ => hp i
  rw [reading,hh,pow_zero,map_one] at hz
  change (1 : J) • Z.form ∈ S.vanish v at hz
  have he : (1 : J) • Z.form = Z.form := by
    apply LinearMap.ext
    intro z
    rw [LinearMap.smul_apply,smul_eq_mul,one_mul]
  rw [he] at hz
  exact hz

end Sheet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Link
end
