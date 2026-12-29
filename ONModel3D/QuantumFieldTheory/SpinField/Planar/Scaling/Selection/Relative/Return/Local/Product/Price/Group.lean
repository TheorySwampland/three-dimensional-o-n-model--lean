module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Price.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Peel

/-! Products of shifted inputs have a fixed polynomial cost in
the radius. A rapidly decaying factor absorbs that cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

open Band.Path (amount amount_mono amount_nonneg)
open Stress.Fixed.Construction.Mesh.Root.Block (width_pos)

variable {M q k p : ℕ} {K θ ρ : ℝ} {J H : List (Fin q)}
    {F G : (Fin q → Series (Fin r) (regular v.fixed)) → (Fin q → Site) →
      Series (Fin r) (regular v.fixed)}

open Meet.Restart.Layer (unitTest)

theorem GrowthAt.input (i : Fin q) : GrowthAt (r := r) v M K [i] (fun f _ => f i) := by
  intro k p hp
  exact ⟨1,zero_lt_one,k,p,hp,1,zero_le_one,fun n _ _ _ _ _ hf => by simpa using hf i⟩

theorem GrowthAt.apply (s : Setup v r) (h : GrowthAt v M K J F) :
    GrowthAt v M K J (fun f y => posterior s (F f y)) := by
  intro k p hp
  obtain ⟨l,j,hj,C,hC,hp₀⟩ := posterior_amount s M k hp
  obtain ⟨θ,hθ,l',j',hj',D,hD,hf⟩ := h l j hj
  refine ⟨θ,hθ,l',j',hj',C*D,mul_nonneg hC hD,fun n hn y hy f B hB => ?_⟩
  refine (hp₀ _).trans ((mul_le_mul_of_nonneg_left (hf n hn y hy f B hB) hC).trans_eq ?_)
  simp only [mul_assoc]

theorem GrowthAt.mul (hF : GrowthAt v M K J F) (hG : GrowthAt v M K H G) :
    GrowthAt v M K (J ++ H) (fun f y => blend (F f y) (G f y)) := by
  intro k p hp
  obtain ⟨θ,hθ,hf⟩ := hF (k+1) (2*p) (by omega)
  obtain ⟨ρ,hρ,hg⟩ := hG (k+1) (2*p) (by omega)
  exact ⟨_,mul_pos hθ hρ,Price.blend hp hf hg⟩

theorem GrowthAt.mul_decay (hF : GrowthAt v M K J F) (hG : DecaysAt v M K H G) :
    DecaysAt v M K (J ++ H) (fun f y => blend (F f y) (G f y)) := by
  intro k p hp θ hθ
  obtain ⟨ρ,hρ,hf⟩ := hF (k+1) (2*p) (by omega)
  have he := Price.blend hp hf (hG (k+1) (2*p) (by omega) _ (div_pos hθ hρ))
  rwa [mul_div_cancel₀ _ hρ.ne'] at he

theorem GrowthAt.sub (hF : GrowthAt v M K J F) (hG : GrowthAt v M K J G) :
    GrowthAt v M K J (fun f y => F f y - G f y) := by
  intro k p hp
  obtain ⟨θ,hθ,hf⟩ := hF k p hp
  obtain ⟨ρ,hρ,hg⟩ := hG k p hp
  exact ⟨max θ ρ,hθ.trans_le (le_max_left ..),Price.combine
    (hf.mono hθ.le (le_max_left ..)) (hg.mono hρ.le (le_max_right ..))
    (fun f y => amount_sub v M k hp _ _)⟩

theorem DecaysAt.add (hF : DecaysAt v M K J F) (hG : DecaysAt v M K J G) :
    DecaysAt v M K J (fun f y => F f y + G f y) :=
  fun k p hp θ hθ => Price.combine (hF k p hp θ hθ) (hG k p hp θ hθ)
    (fun _ _ => amount_add v M k hp _ _)
theorem growth_group (s : Setup v r) (J : List (Fin q))
    (g : (Fin q → Test) → Fin q → Test)
    (x : (Fin q → Site) → Fin q → Site)
    (hg : ∀ i, GrowthAt v M K [i] (fun f _ => g f i))
    (hx : ∀ i, Moves m K (fun y => x y i)) :
    GrowthAt v M K J (fun f y => groupedSeries s J (g f) (x y)) := by
  induction J with
  | nil =>
    intro k p hp
    let e := (embed (unitTest v.estimates) : Test)
    refine ⟨1,zero_lt_one,k,p,hp,amount v M k p e,amount_nonneg ..,fun n _ y _ f B _ => ?_⟩
    rw [one_pow,mul_one,List.map_nil,List.prod_nil,mul_one]
    exact le_rfl
  | cons i J ih => exact ((hg i).shift (hx i)).mul ih

theorem growth_table (s : Setup v r) (J : List (Fin q)) :
    GrowthAt v M K J (groupedSeries s J) :=
  growth_group s J id id GrowthAt.input Moves.site

theorem growth_split (s : Setup v r) (pivot : Fin q) (J : List (Fin q)) :
    GrowthAt v M K (pivot::J)
      (fun f y => splitError s J (f pivot) f (fun i => width m • (y i-y pivot))) := by
  have hX : GrowthAt v M K J
      (fun f y => groupedSeries s J f (fun i => width m • (y i-y pivot))) :=
    growth_group s J id _ GrowthAt.input
      (fun i => ((Moves.site i).sub (Moves.site pivot)).scale)
  have h : GrowthAt (r := r) v M K [pivot] (fun f _ => f pivot) := GrowthAt.input _
  exact ((h.mul hX).apply s).sub ((h.apply s).mul (hX.apply s))

theorem decay_step (s : Setup v r) (J : List (Fin q)) (hJ : J.Nodup)
    (h : ∀ i (H : List (Fin q)), (i::H).Nodup → DecaysAt v M K (i::H)
      (fun f y => splitError s H (f i) f (fun j => width m • (y j-y i)))) :
    DecaysAt v M K J (stepError s J) := by
  induction J with
  | nil =>
    intro k p hp θ _
    refine ⟨k,p,hp,0,le_rfl,fun _ _ _ _ _ _ _ => ?_⟩
    simp only [stepError_nil,amount,map_zero,Band.Path.size_zero v,sum_const_zero,zero_mul]
    exact le_rfl
  | cons i J ih =>
    rw [show stepError s (i::J) = _ from
      funext fun f => funext fun y => stepError_cons s i J f y]
    have h₁ := (h i J hJ).shift (Moves.site i)
    have h₂ := ((GrowthAt.input (v := v) (M := M) (K := K) i).apply s).shift (Moves.site i)
    exact h₁.add (h₂.mul_decay (ih (List.nodup_cons.mp hJ).2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
