module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Color.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Contact.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Rotate


/-! Choose the equivariant pair of magnetic graphs after continuation. The observed limits are preserved by transporting each ordinary test with the inverse color change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Color

open Network Network.Flow Finset Module
open Flow.Slot (Mass Room)
open Mark.Orbit (push permute polarity)
open Mark.Book (Remote)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
open Restart.Symmetry (Signed)
open UniqueCFT.Rigidity.Arc (Jet)
open scoped Classical Topology

variable {κ : Type} {F : Network.Flow.Frame κ} {q γ : ℝ} {η : Wide} {n : ℕ}
    {P : Probes n F q} {R : Family → Jet ℂ n}

open Restart.Symmetry (Group3 bits)
open Filter Selection.Return.Local.Response
open Word (attach)
attribute [local instance] jetGroup jetSpace jetComplete

variable {v : ℝ} (h : Room F q η γ) (b : Flow.Slot.Placement F q)
    (hc : Full.Chart η P R) (hs : Full.Signs F R)
    {D : Word.Data n} (hd : SignedCost F R D)
    (Y : Fin 2 → Values n (Mass F q)) (hy : ∀ i, Contact.Reads F v R P D i (Y i))


local notation "G" => Signed (Fin 2)

def sectionAt (g : G) (i : Fin 2) : Values n (Mass F q) :=
  fun j => Mark.Orbit.action g (fun l => Y l j) i

def project (i : Fin 2) : Values n (Mass F q) :=
  fun j => Mark.Orbit.project (fun l => Y l j) i

theorem section_eq (g : G) (i : Fin 2) :
    sectionAt Y g i = g.sign i • (fun j => push g⁻¹ (Y (g.perm i) j)) := rfl

theorem project_eq (i : Fin 2) :
    project Y i = (Fintype.card G : ℝ)⁻¹ • ∑ g : G, sectionAt Y g i := by
  funext j
  simp only [project,Mark.Orbit.project_apply,Pi.smul_apply,Finset.sum_apply,sectionAt]

theorem push_project (g : G) (i : Fin 2) (j : Index n) :
    push g (project Y i j) = g.sign i • project Y (g.perm i) j := by
  let x := Mark.Orbit.project (fun l => Y l j)
  have he : g.sign i • push g⁻¹ (x (g.perm i)) = x i := congrFun (Mark.Orbit.fixed g _) i
  have hp : push g (push g⁻¹ (x (g.perm i))) = x (g.perm i) := by
    rw [Mark.Orbit.push_mul,mul_inv_cancel]
    have ht := congrFun (Mark.Orbit.fixed 1 (fun l => Y l j)) (g.perm i)
    rw [Mark.Orbit.action_apply,inv_one] at ht
    change (1:ℝ) • push 1 (x (g.perm i)) = _ at ht
    rwa [one_smul] at ht
  change push g (x i) = g.sign i • x (g.perm i)
  rw [← he,map_smul,hp]

theorem permute_plain (g : G) {O : Family} (ho : Plain O) : Plain (permute g O) := by
  have he (z : Item) : (Mark.Orbit.changeItem g z).marks = z.marks := by cases z <;> rfl
  exact fun i => (he _).trans (ho i)

include h b hc hs hd hy

theorem reads_section (g : G) (i : Fin 2) :
    Contact.Reads F v R P D i (sectionAt Y g i) := by
  intro O ho hO
  let w := attach O i F.ends.unit
  let O' := permute g O
  have hv : Initial.Place.Valid F w := ho.join h.fit.one (h.centerLeg b i)
  have hw : Plain w := hO.join (fun _ => rfl)
  have ho' := Full.permuted g ho
  have hl := hy (g.perm i) O' ho' (permute_plain g hO)
  have h₁ := Full.turn g⁻¹ hc hs (ho'.join h.fit.one) (Y (g.perm i))
  have h₂ : permute g⁻¹ O' = O := by
    simpa only [inv_inv] using Full.permute_inverse g⁻¹ O
  have h₃ : polarity g⁻¹ O' = polarity g O := by
    have he := Mark.Orbit.polarity_mul g⁻¹ g O
    rw [inv_mul_cancel] at he
    have hp : polarity 1 O = 1 :=
      Finset.prod_eq_one fun i _ => by rw [ite_eq_left (hO i)]; rfl
    have hh : polarity g O * polarity g O = 1 := by
      rw [← sq,← sq_abs,Mark.Orbit.abs_polarity,one_pow]
    rw [hp] at he
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hh) (he.symm.trans hh.symm)
  rw [h₂,h₃] at h₁
  rw [section_eq,Level.pair_smul,h₁,smul_smul,mul_comm]
  refine (hl.const_smul _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' := hd g w hv hw v t ht
  have hp : polarity g w = polarity g O * g.sign i := by
    rw [show w = Flow.join O (Flow.leaf ((0,F.ends.unit),i)) from rfl,Full.polarity_join]
    exact congrArg _ (Fin.prod_univ_one (fun _ => g.sign i))
  rw [hp,show w = Flow.join O (Flow.leaf ((0,F.ends.unit),i)) from rfl,Full.permute_join] at ht'
  exact ht'

theorem reads_project (i : Fin 2) :
    Contact.Reads F v R P D i (project Y i) := by
  intro O ho hO
  have he (g : G) : pair (P O) (sectionAt Y g i) = pair (P O) (Y i) :=
    tendsto_nhds_unique (reads_section h b hc hs hd Y hy g i O ho hO) (hy i O ho hO)
  rw [project_eq,Level.pair_smul,Level.pair_sum]
  simp_rw [he]
  rw [Initial.Orbit.mean]
  exact hy i O ho hO

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Color
end
