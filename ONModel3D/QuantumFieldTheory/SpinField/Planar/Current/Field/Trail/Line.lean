module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail.Step

/-! A path ending at a specified site or at one physical field end.
The sum can run in either direction. In particular the terminal field
does not add another site to the jump graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail

open Filter NonGaussian StatisticalMechanics.Susceptibility.Average
open Transfer (Reading)
open scoped Topology

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (g : Bridge.Graph V E)

def start (f : V → ℝ) : Weight V →ₗ[ℝ] Column V where
  toFun F x := f x • hold x F
  map_add' _ _ := by funext x; simp only [map_add,smul_add,Pi.add_apply]
  map_smul' c _ := by funext x; simp only [map_smul,Pi.smul_apply,RingHom.id_apply,smul_comm _ c]

def stop (y : V) : Weight V →ₗ[ℝ] Column V := start (Pi.single y 1)

omit [Fintype V] in
theorem start_apply (f : V → ℝ) (F : Weight V) (x : V) :
    start f F x = f x • hold x F := rfl

omit [Fintype V] in
theorem stop_apply (y : V) (F : Weight V) (x : V) :
    stop y F x = if x = y then hold x F else 0 := by
  simp only [stop,start_apply,Pi.single_apply,ite_smul,one_smul,zero_smul]

def route (f : V → ℝ) (x : V) : Weight V →ₗ[ℝ] Weight V :=
  (LinearMap.proj x).comp ((paths g).toLinearMap.comp (start f))

def line (x y : V) : Weight V →ₗ[ℝ] Weight V := route g (Pi.single y 1) x

theorem route_apply (f : V → ℝ) (x : V) (F : Weight V) :
    route g f x F = paths g (start f F) x := rfl

theorem line_apply (x y : V) (F : Weight V) :
    line g x y F = paths g (stop y F) x := rfl

theorem route_eq (f : V → ℝ) (x : V) (F : Weight V) :
    route g f x F = f x • hold x F + ∑ y, g.jump x y • hold x (route g f y F) := by
  have ht := (paths_eq g (start f F) _).mp rfl
  exact congrFun ht x

theorem paths_cut (F : V → Reading V) (x : V) :
    Tendsto (fun n => cut (Transfer.paths g n F x)) atTop
      (𝓝 (paths g (fun y => cut (F y)) x)) := by
  let G := fun y => cut (F y)
  have he (n : ℕ) :
      (fun y => cut (Transfer.paths g n F y)) = (∑ i ∈ Finset.range n, step g ^ i) G := by
    induction n with
    | zero => funext y; simp
    | succ n ih =>
      rw [Finset.sum_range_succ']
      simp only [pow_succ',← Finset.mul_sum,add_apply,
        mul_apply_eq_comp,pow_zero,one_apply_eq_self,← ih]
      funext y
      simp only [step_apply,hold_cut,Transfer.paths_succ,Pi.add_apply,
        Transfer.step_apply,map_add,map_sum,map_smul,G]
      rw [add_comm]
  have hc : Continuous fun L : Column V →L[ℝ] Column V => L G x :=
    (continuous_apply x).comp (ContinuousLinearMap.apply ℝ (Column V) G).continuous
  refine ((hc.tendsto _).comp (step_sum g).hasSum.tendsto_sum_nat).congr ?_
  exact fun n => (congrFun (he n) x).symm

theorem paths_mono : Monotone (paths g) := by
  intro F G h x q
  have ht (K : Column V) : Tendsto (fun n => cut (Transfer.paths g n (fun y => lift (K y)) x) q)
      atTop (𝓝 (paths g K x q)) := by
    have he := paths_cut g (fun y => lift (K y)) x
    simp only [cut_lift] at he
    exact (continuous_eval_const q).continuousAt.tendsto.comp he
  refine le_of_tendsto_of_tendsto' (ht F) (ht G) fun n => ?_
  exact Transfer.paths_mono g n q.property.1 (fun y r _ _ => h y (cap r)) x

theorem route_nonneg {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) {F : Weight V} (hF : 0 ≤ F)
    (x : V) : 0 ≤ route g f x F := by
  have hn : 0 ≤ start f F := fun y => smul_nonneg (hf y) (hold_nonneg y hF)
  exact ((map_zero (paths g)).ge.trans (paths_mono g hn)) x

theorem line_nonneg {F : Weight V} (hF : 0 ≤ F) (x y : V) : 0 ≤ line g x y F :=
  route_nonneg g (f := Pi.single y 1)
    (fun i => by rw [Pi.single_apply]; exact ite_nonneg zero_le_one le_rfl) hF x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail
end
