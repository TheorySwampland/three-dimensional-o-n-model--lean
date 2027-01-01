module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Contact

/-! Read the complete contact correction including its restored magnetic unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Letter.Period Letter.Period.Magnetic.Germ
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {o : F.Tables} {r : ℕ} {u : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    (D : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient D M) J) (T : Fin r → J)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {N : Tuning κ} (A : Motor F N r o)

local notation "H₀" => F.halo N A.density A.density_weight A.zeroth A.zeroth_weight
local notation "K₀" => F.contactTerm N A.dual A.dual_weight H₀ A.near A.near_weight
  A.zeroth A.first A.zeroth_weight A.first_weight
local notation "W₀" => π ∘ read o u x D M (F.husks N A.zeroth A.zeroth_weight)
local notation "R₀" => colors D M π T u x A.near

variable (hK : 1 ≤ F.bound) (t : Rooted)

def endpoints (u : Wide) (x : (Fin r → ℝ) → Table.Map F.Tone) (t : Rooted) (i : κ) : J :=
  ∑ k, F.ends.right i k • π (read o u x D M (F.stems N k A.first A.first_weight) t)

include hx h₀ in
theorem charged_read (k : Fin F.ends.count) (c : Fin 2) :
    colors D M π T u x (charged A) c k =
      ∑ i, F.ends.right i k •
        (matrixRead D M π u x A.dual *ᵥ (R₀ c ∘ Sum.inl)) i := by
  erw [colors,charged,pick_charge D M π T hx h₀]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [pick_act D M π T hx h₀]
  rfl

include hx h₀ hK in
theorem contact_sum :
    ∑ k, result D M π T u x (K₀ (some (.inr k))) t =
      endpoints D M π A u x t ⬝ᵥ
        (matrixRead D M π u x A.dual *ᵥ (R₀ t.2.2 ∘ Sum.inl)) := by
  simp only [contact_end D M π T hx h₀ A hK t,charged_read D M π T hx h₀ A,
    endpoints,dotProduct,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm,smul_mul_assoc]

local notation "B₀" => F.contact N A.dual A.dual_weight H₀ A.near A.near_weight
  A.zeroth A.first A.zeroth_weight A.first_weight

include hx h₀ hK in
theorem contact :
    result D M π T u x B₀ t =
      result D M π T u x H₀ t -
        (∑ c, (W₀) (t.1,t.2.1,c) * R₀ t.2.2 (.inr c)) +
      endpoints D M π A u x t ⬝ᵥ (matrixRead D M π u x A.dual *ᵥ (R₀ t.2.2 ∘ Sum.inl)) := by
  rw [Frame.contact,result_sum D M π T hx h₀,Fintype.sum_option,Fintype.sum_sum_type,
    contact_halo D M π T hx h₀ A hK t,contact_sum D M π T hx h₀ A hK t]
  simp only [contact_point D M π T hx h₀ A hK t,Finset.sum_neg_distrib,sub_eq_add_neg,add_assoc]

include hx h₀ hK in
theorem touch {m : J}
    (hc : ∀ c, R₀ t.2.2 (.inr c) = if c = t.2.2 then m else 0) :
    result D M π T u x A.touch t =
      (result D M π T u x H₀ t - (W₀) t * m +
      endpoints D M π A u x t ⬝ᵥ (matrixRead D M π u x A.dual *ᵥ (R₀ t.2.2 ∘ Sum.inl))) *
        π (read o u x D M A.soft ()) := by
  have he : result D M π T u x A.touch t =
      result D M π T u x B₀ t * π (read o u x D M A.soft ()) := by
    rw [result,result,row,row,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hm : read o u x D M A.touch (t,i) =
        read o u x D M B₀ (t,i) * read o u x D M A.soft () :=
      sample_mul D M (analytic o u hx h₀ B₀ (t,i)) (analytic o u hx h₀ A.soft ())
    rw [hm,map_mul,mul_right_comm]
  rw [he,contact D M π T hx h₀ A hK t]
  simp only [hc,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
