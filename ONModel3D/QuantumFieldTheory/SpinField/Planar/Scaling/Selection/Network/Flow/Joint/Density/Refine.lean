module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Switch

/-! The refinement multiplies every insertion direction by the same
scalar, sampled at the number of touched points less one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Letter.Period Letter.Period.Magnetic.Germ
open Flow.Room (SoundAt tag)
open Mark (Trace)
open Flow.Frame (Place)
open scoped Classical

variable {κ : Type} {F : Frame κ} {N : Tuning κ} {o : F.Tables} {r : ℕ}
    {E : F.Quantity o (Place r)} (S : F.Quantity o ℕ) (hs : S.weight = Weight.one)
    {a : Family × Sphere} (he : E.weight = F.placed r) (ha : SoundAt F N F.bound a)
    (W : Family → ℝ) (j : Fin r)

local notation "c₀" => ((Subtype.val (Frame.finer F (Tuning.finer N)))⁻¹)^(Frame.touched F (tag a)-1)
local notation "b₀" => (Prod.fst (Frame.yielded F (Tuning.finer N) (tag a)),Prod.snd a)
local notation "E₁" => Frame.refined F (Tuning.finer N) (Subtype.val (Frame.finer F (Tuning.finer N))) E S hs

include he ha in
theorem unchanged_form (ht : F.touched (tag a) = 0) :
    (E₁).form W (a.1,a.2,j) = E.form W (a.1,a.2,j) := by
  have hb : (a.1,a.2,j) ∈ {p : Place r | F.touched p = 0} := ht
  unfold Frame.refined Symbol.sum
  dsimp only
  rw [Fintype.sum_bool]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
  · apply preserve W he ha.bound
    exact Set.indicator_of_mem hb _
  apply disabled
  apply Set.indicator_of_notMem
  exact fun h => h hb

include he ha in
theorem changed_form (ht : F.touched (tag a) ≠ 0) :
    (E₁).form W (a.1,a.2,j) =
      c₀ * (E.form W ((b₀).1,a.2,j) * S.form W (F.touched (tag a)-1)) := by
  have hb : (a.1,a.2,j) ∉ {p : Place r | F.touched p = 0} := ht
  unfold Frame.refined Symbol.sum
  dsimp only
  rw [Fintype.sum_bool]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add _)
  · apply disabled
    exact Set.indicator_of_notMem hb _
  rw [Bool.cond_false,paid]
  · rw [Set.indicator_of_mem (Set.mem_compl hb)]
    rfl
  change Weight.Pays (E.weight.pull (F.yielded N.finer) (F.measurable_yielded _))
    (F.placed r) ({p : Place r | F.touched p = 0}ᶜ.indicator
      fun p => (F.finer N.finer).val⁻¹ ^ (F.touched p-1)) F.bound (a.1,a.2,j)
  rw [he,Weight.Pays,Set.indicator_of_mem (Set.mem_compl hb)]
  exact ha.changePrice ht

variable {J : Type} [CommRing J] [Algebra ℝ J] {u : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)
    (Z : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient Z M) J) (T : Fin r → J)

include he ha hx h₀ in
theorem changed (ht : F.touched (tag a) ≠ 0) :
    atPlace u x Z M π T (E₁) a =
      algebraMap ℝ J c₀ * π (read o u x Z M S (F.touched (tag a)-1)) *
        atPlace u x Z M π T E b₀ := by
  have h (i : Fin r) :
      read o u x Z M (E₁) (a.1,a.2,i) =
        sample Z M (fun _ => c₀) *
          (read o u x Z M E ((b₀).1,a.2,i) * read o u x Z M S (F.touched (tag a)-1)) := by
    have hv := analytic o u hx h₀ E ((b₀).1,a.2,i)
    have hw := analytic o u hx h₀ S (F.touched (tag a)-1)
    have hf : scalar o u x (E₁) (a.1,a.2,i) = fun z =>
        c₀ * (scalar o u x E ((b₀).1,a.2,i) z * scalar o u x S (F.touched (tag a)-1) z) :=
      funext fun z => changed_form S hs he ha (chart o u x z) i ht
    rw [read,hf]
    exact (sample_mul Z M (analyticAt_const (v := c₀)) (hv.mul hw)).trans
      (congrArg (_ * ·) (sample_mul Z M hv hw))
  have hc : π (sample Z M (fun _ => c₀)) = algebraMap ℝ J c₀ := by
    rw [sample_const,map_smul,map_one,Algebra.smul_def,mul_one]
  simp only [atPlace,row,h,map_mul,hc,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
